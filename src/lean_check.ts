import { accessSync, constants, existsSync, mkdtempSync, realpathSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, isAbsolute, join, relative, sep } from "node:path";

export const PINNED_LEAN_VERSION = "4.37.1";

export const ALLOWED_LEAN_AXIOMS: readonly string[] = [
  "Classical.choice",
  "Quot.sound",
  "propext",
];

export const DEFAULT_LEAN_TIMEOUT_MS = 60_000;

export interface LeanCheckResult {
  version: string;
  checked: number;
  axioms: string[];
}

export interface CheckLeanOptions {
  readonly timeoutMs?: number;
  readonly env?: Readonly<Record<string, string | undefined>>;
}

export class LeanCheckError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "LeanCheckError";
  }
}

const ALLOWED_AXIOM_SET: ReadonlySet<string> = new Set(ALLOWED_LEAN_AXIOMS);

const STRIPPED_ENV_KEYS: ReadonlySet<string> = new Set([
  "LEAN_PATH",
  "LEAN_SRC_PATH",
  "LEAN_USER_PATH",
  "LEAN_SYSROOT",
  "LEAN_CC",
  "LAKE_PKG_PATH",
  "LAKE_HOME",
  "DYLD_LIBRARY_PATH",
  "DYLD_INSERT_LIBRARIES",
  "LD_PRELOAD",
  "LD_LIBRARY_PATH",
]);

const FORBIDDEN_KEYWORDS: ReadonlySet<string> = new Set([
  "macro",
  "macro_rules",
  "elab",
  "elab_rules",
  "syntax",
  "declare_syntax_cat",
  "syntax_cat",
  "notation",
  "infix",
  "infixl",
  "infixr",
  "prefix",
  "postfix",
  "initialize",
  "builtin_initialize",
  "run_cmd",
  "run_meta",
  "run_tac",
  "include_str",
  "include_bytes",
  "native_decide",
]);

const FORBIDDEN_IDENT_SEGMENTS: ReadonlySet<string> = new Set([
  "ofReduceBool",
  "trustCompiler",
  "lcProof",
  "lcErased",
  "lcCast",
  "unsafeCast",
  "unsafeIO",
]);

const FORBIDDEN_ATTRIBUTES: ReadonlySet<string> = new Set([
  "extern",
  "implemented_by",
  "csimp",
  "init",
  "builtin_init",
  "command_elab",
  "term_elab",
  "tactic",
  "macro",
  "app_unexpander",
  "delab",
  "unsafe",
  "export",
  "builtin_command_elab",
  "builtin_term_elab",
  "builtin_tactic",
  "builtin_macro",
  "macro_inline",
]);

const ALLOWED_SET_OPTIONS: ReadonlyMap<string, ReadonlySet<string>> = new Map([
  ["autoImplicit", new Set(["false"])],
  ["relaxedAutoImplicit", new Set(["false"])],
  ["linter.unusedVariables", new Set(["false"])],
  ["linter.unusedVariables.funArgs", new Set(["false"])],
  ["linter.unusedVariables.patternVars", new Set(["false"])],
  ["linter.unusedSimpArgs", new Set(["false"])],
  ["linter.unnecessarySeqFocus", new Set(["false"])],
  ["linter.unusedTactic", new Set(["false"])],
]);

const BENIGN_LINTER_WARNING_KINDS: ReadonlySet<string> = new Set([
  "linter.unusedVariables",
  "linter.unusedSimpArgs",
  "linter.unnecessarySeqFocus",
  "linter.extra.unnecessarySeqFocus",
  "linter.extra.unreachableTactic",
  "linter.unusedTactic",
  "linter.unnecessarySimpa",
  "linter.unnecessaryRwa",
  "linter.unusedRCasesPattern",
  "linter.unusedSectionVars",
]);

const COMMAND_START_KEYWORDS: ReadonlySet<string> = new Set([
  "import",
  "module",
  "namespace",
  "section",
  "end",
  "mutual",
  "open",
  "variable",
  "universe",
  "set_option",
  "attribute",
  "theorem",
  "def",
  "abbrev",
  "inductive",
  "coinductive",
  "structure",
  "class",
  "instance",
  "example",
  "axiom",
  "opaque",
  "private",
  "protected",
  "noncomputable",
  "unsafe",
  "partial",
  "deriving",
]);

const SAFE_QUOTED_SEGMENT_RE = /^[A-Za-z_][A-Za-z0-9_']*$/;
const ALLOWED_IMPORT_RE = /^(?:Std|Init)(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/;
const VERSION_LINE_RE = /^Lean \(version ([^,)\s]+)(?:,|\))/;
const NO_AXIOMS_RE = /^'([^']+)' does not depend on any axioms$/;
const DEPENDS_AXIOMS_RE = /^'([^']+)' depends on axioms: \[([^\]]+)\]$/;

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function readStringField(obj: Record<string, unknown>, key: string, ctx: string): string {
  const value = obj[key];
  if (typeof value !== "string") {
    throw new LeanCheckError(`Invalid ${ctx}: missing string field '${key}'`);
  }
  return value;
}

function readStringArrayField(obj: Record<string, unknown>, key: string, ctx: string): string[] {
  const value = obj[key];
  if (!Array.isArray(value)) {
    throw new LeanCheckError(`Invalid ${ctx}: missing array field '${key}'`);
  }
  const result: string[] = [];
  for (const item of value) {
    if (typeof item !== "string") {
      throw new LeanCheckError(`Invalid ${ctx}: non-string element in '${key}'`);
    }
    result.push(item);
  }
  return result;
}

function readLinePos(obj: Record<string, unknown>, ctx: string): number {
  const pos = obj.pos;
  if (!isRecord(pos) || typeof pos.line !== "number" || !Number.isSafeInteger(pos.line) || pos.line < 1) {
    throw new LeanCheckError(`Invalid ${ctx}: missing valid pos.line`);
  }
  return pos.line;
}

interface LeanDiagnostic {
  readonly severity: string;
  readonly kind: string;
  readonly data: string;
  readonly fileName: string;
  readonly line: number;
}

function parseLeanJsonDiagnostics(stdout: string, ctx: string): LeanDiagnostic[] {
  const diagnostics: LeanDiagnostic[] = [];
  const trimmed = stdout.trim();
  if (trimmed === "") return diagnostics;
  for (const rawLine of trimmed.split(/\r?\n/)) {
    const lineText = rawLine.trim();
    if (lineText === "") continue;
    let parsed: unknown;
    try {
      parsed = JSON.parse(lineText);
    } catch {
      throw new LeanCheckError(`Unexpected non-JSON output from Lean (${ctx}): ${lineText.slice(0, 200)}`);
    }
    if (!isRecord(parsed)) {
      throw new LeanCheckError(`Unexpected non-object JSON output from Lean (${ctx})`);
    }
    const severity = readStringField(parsed, "severity", `${ctx} diagnostic`);
    const data = readStringField(parsed, "data", `${ctx} diagnostic`);
    const fileName = readStringField(parsed, "fileName", `${ctx} diagnostic`);
    const kind = typeof parsed.kind === "string" ? parsed.kind : "";
    const line = readLinePos(parsed, `${ctx} diagnostic`);
    diagnostics.push({ severity, kind, data, fileName, line });
  }
  return diagnostics;
}

interface ParsedAxiomLine {
  readonly theoremName: string;
  readonly axioms: readonly string[];
}

function parsePrintAxiomsOutput(data: string): ParsedAxiomLine | null {
  const trimmed = data.trim();
  const noneMatch = NO_AXIOMS_RE.exec(trimmed);
  if (noneMatch) {
    const theoremName = noneMatch[1];
    if (!theoremName) return null;
    return { theoremName, axioms: [] };
  }
  const depsMatch = DEPENDS_AXIOMS_RE.exec(trimmed);
  if (depsMatch) {
    const theoremName = depsMatch[1];
    const listText = depsMatch[2];
    if (!theoremName || !listText) return null;
    const rawAxioms = listText.split(",").map((part) => part.trim());
    if (rawAxioms.length === 0 || rawAxioms.some((ax) => ax.length === 0 || /\s/.test(ax))) {
      return null;
    }
    return { theoremName, axioms: rawAxioms };
  }
  return null;
}

function validateAxiomList(theoremName: string, axioms: readonly string[]): string[] {
  const seen = new Set<string>();
  for (const ax of axioms) {
    if (ax === "sorryAx") {
      throw new LeanCheckError(`Theorem '${theoremName}' depends on forbidden axiom 'sorryAx'`);
    }
    if (!ALLOWED_AXIOM_SET.has(ax)) {
      throw new LeanCheckError(`Theorem '${theoremName}' depends on disallowed axiom '${ax}'`);
    }
    if (seen.has(ax)) {
      throw new LeanCheckError(`Repeated axiom '${ax}' in audit output for '${theoremName}'`);
    }
    seen.add(ax);
  }
  return [...seen].sort();
}

type TokenKind = "ident" | "command" | "string" | "char" | "number" | "punct";

interface LeanToken {
  readonly kind: TokenKind;
  readonly raw: string;
  readonly canonical: string;
  readonly hasQuotedSegment: boolean;
  readonly line: number;
  readonly column: number;
}

function isIdentStart(ch: string): boolean {
  if (ch.length === 0) return false;
  const code = ch.charCodeAt(0);
  if ((code >= 0x41 && code <= 0x5a) || (code >= 0x61 && code <= 0x7a) || code === 0x5f) {
    return true;
  }
  if (code < 0x80) return false;
  // Non-ASCII letters/subscripts allowed in Lean identifiers, excluding delimiters/operators.
  if ("«»⟨⟩→←↔∀∃λ×≤≥≠∧∨¬·∶≔∈∉⊆⊂∪∩⊢⊣".includes(ch)) return false;
  return /\p{L}/u.test(ch);
}

function isIdentContinue(ch: string): boolean {
  if (ch.length === 0) return false;
  const code = ch.charCodeAt(0);
  if (
    (code >= 0x41 && code <= 0x5a) ||
    (code >= 0x61 && code <= 0x7a) ||
    (code >= 0x30 && code <= 0x39) ||
    code === 0x5f ||
    code === 0x27 || // '
    code === 0x3f || // ?
    code === 0x21 // !
  ) {
    return true;
  }
  if (code < 0x80) return false;
  if ("«»⟨⟩→←↔∀∃λ×≤≥≠∧∨¬·∶≔∈∉⊆⊂∪∩⊢⊣".includes(ch)) return false;
  return /[\p{L}\p{N}]/u.test(ch);
}

function isDigit(ch: string): boolean {
  const code = ch.charCodeAt(0);
  return code >= 0x30 && code <= 0x39;
}

function lexLean(source: string): LeanToken[] {
  const tokens: LeanToken[] = [];
  let i = 0;
  let line = 1;
  let col = 1;
  const n = source.length;

  const advance = (count = 1): void => {
    for (let k = 0; k < count && i < n; k++) {
      if (source[i] === "\n") {
        line++;
        col = 1;
      } else {
        col++;
      }
      i++;
    }
  };

  const peek = (offset = 0): string => {
    const idx = i + offset;
    return idx < n ? (source[idx] ?? "") : "";
  };

  while (i < n) {
    const ch = peek();

    // Whitespace
    if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
      advance();
      continue;
    }

    // Line comment: -- ...
    if (ch === "-" && peek(1) === "-") {
      advance(2);
      while (i < n && peek() !== "\n") {
        advance();
      }
      continue;
    }

    // Nested block comment: /- ... -/ (including doc comments /-- and /-!)
    if (ch === "/" && peek(1) === "-") {
      const startLine = line;
      advance(2);
      let depth = 1;
      while (i < n && depth > 0) {
        if (peek() === "/" && peek(1) === "-") {
          depth++;
          advance(2);
        } else if (peek() === "-" && peek(1) === "/") {
          depth--;
          advance(2);
        } else {
          advance();
        }
      }
      if (depth !== 0) {
        throw new LeanCheckError(`Unterminated block comment starting at line ${startLine}`);
      }
      continue;
    }

    const tokLine = line;
    const tokCol = col;

    // Raw string literal: r#"..."#
    if (ch === "r" && peek(1) === "#") {
      let hashes = 0;
      while (peek(1 + hashes) === "#") hashes++;
      if (peek(1 + hashes) === '"') {
        const start = i;
        advance(2 + hashes);
        let closed = false;
        while (i < n) {
          if (peek() === '"') {
            let closeHashes = 0;
            while (closeHashes < hashes && peek(1 + closeHashes) === "#") {
              closeHashes++;
            }
            if (closeHashes === hashes) {
              advance(1 + hashes);
              closed = true;
              break;
            }
          }
          advance();
        }
        if (!closed) {
          throw new LeanCheckError(`Unterminated raw string literal starting at line ${tokLine}`);
        }
        const raw = source.slice(start, i);
        tokens.push({ kind: "string", raw, canonical: raw, hasQuotedSegment: false, line: tokLine, column: tokCol });
        continue;
      }
    }

    // String literal: "..."
    if (ch === '"') {
      const start = i;
      advance();
      let closed = false;
      while (i < n) {
        const c = peek();
        if (c === "\\") {
          advance(2);
          continue;
        }
        if (c === '"') {
          advance();
          closed = true;
          break;
        }
        advance();
      }
      if (!closed) {
        throw new LeanCheckError(`Unterminated string literal starting at line ${tokLine}`);
      }
      const raw = source.slice(start, i);
      tokens.push({ kind: "string", raw, canonical: raw, hasQuotedSegment: false, line: tokLine, column: tokCol });
      continue;
    }

    // Character literal: 'a', '\n', '\x41', '\u0041'
    if (ch === "'") {
      let charLen = 0;
      if (peek(1) === "\\") {
        const esc = peek(2);
        if (esc === "x" && peek(5) === "'") charLen = 6;
        else if (esc === "u" && peek(7) === "'") charLen = 8;
        else if (esc !== "" && peek(3) === "'") charLen = 4;
      } else if (peek(1) !== "" && peek(1) !== "'" && peek(1) !== "\n" && peek(2) === "'") {
        charLen = 3;
      }
      if (charLen > 0) {
        const raw = source.slice(i, i + charLen);
        advance(charLen);
        tokens.push({ kind: "char", raw, canonical: raw, hasQuotedSegment: false, line: tokLine, column: tokCol });
        continue;
      }
    }

    // Hash commands: #print, #eval, #eval!, #exit, #guard, ...
    if (ch === "#" && isIdentStart(peek(1))) {
      const start = i;
      advance();
      while (i < n && isIdentContinue(peek())) {
        advance();
      }
      const raw = source.slice(start, i);
      tokens.push({ kind: "command", raw, canonical: raw, hasQuotedSegment: false, line: tokLine, column: tokCol });
      continue;
    }

    // Attribute opener @[
    if (ch === "@" && peek(1) === "[") {
      advance(2);
      tokens.push({ kind: "punct", raw: "@[", canonical: "@[", hasQuotedSegment: false, line: tokLine, column: tokCol });
      continue;
    }

    // Two-char punctuation :=
    if (ch === ":" && peek(1) === "=") {
      advance(2);
      tokens.push({ kind: "punct", raw: ":=", canonical: ":=", hasQuotedSegment: false, line: tokLine, column: tokCol });
      continue;
    }

    // Identifier (possibly dotted and/or containing safe «...» segments)
    if (isIdentStart(ch) || ch === "«") {
      const rawParts: string[] = [];
      const canonicalParts: string[] = [];
      let hasQuotedSegment = false;

      const readSegment = (): boolean => {
        if (peek() === "«") {
          const segStartLine = line;
          advance();
          const innerStart = i;
          while (i < n && peek() !== "»") {
            advance();
          }
          if (peek() !== "»") {
            throw new LeanCheckError(`Unterminated French-quoted identifier starting at line ${segStartLine}`);
          }
          const inner = source.slice(innerStart, i);
          advance(); // consume »
          if (!SAFE_QUOTED_SEGMENT_RE.test(inner)) {
            throw new LeanCheckError(
              `Disallowed French-quoted identifier «${inner.slice(0, 60)}» at line ${segStartLine}`,
            );
          }
          hasQuotedSegment = true;
          rawParts.push(`«${inner}»`);
          canonicalParts.push(inner);
          return true;
        }
        if (isIdentStart(peek())) {
          const segStart = i;
          advance();
          while (i < n && isIdentContinue(peek())) {
            advance();
          }
          const seg = source.slice(segStart, i);
          rawParts.push(seg);
          canonicalParts.push(seg);
          return true;
        }
        return false;
      };

      readSegment();
      while (peek() === "." && (isIdentStart(peek(1)) || peek(1) === "«")) {
        advance(); // consume '.'
        readSegment();
      }

      tokens.push({
        kind: "ident",
        raw: rawParts.join("."),
        canonical: canonicalParts.join("."),
        hasQuotedSegment,
        line: tokLine,
        column: tokCol,
      });
      continue;
    }

    // Numeric literal
    if (isDigit(ch)) {
      const start = i;
      advance();
      while (i < n && (isDigit(peek()) || peek() === "_" || /[a-fA-FxXoObB]/.test(peek()))) {
        advance();
      }
      const raw = source.slice(start, i);
      tokens.push({ kind: "number", raw, canonical: raw, hasQuotedSegment: false, line: tokLine, column: tokCol });
      continue;
    }

    // Single-character punctuation / symbol
    advance();
    tokens.push({ kind: "punct", raw: ch, canonical: ch, hasQuotedSegment: false, line: tokLine, column: tokCol });
  }

  return tokens;
}

interface DeclaredTheorem {
  readonly canonicalName: string;
  readonly leanSyntaxName: string;
  readonly line: number;
}

interface EmbeddedAudit {
  readonly rawTarget: string;
  readonly canonicalTarget: string;
  readonly activeNamespace: readonly string[];
  readonly line: number;
}

interface ScopeEntry {
  readonly kind: "namespace" | "section" | "mutual";
  readonly canonicalSegments: string[];
  readonly syntaxSegments: string[];
}

interface AnalyzedSource {
  readonly theorems: readonly DeclaredTheorem[];
  readonly commandLines: readonly number[];
  readonly embeddedAuditByLine: ReadonlyMap<number, string>;
  readonly imports: readonly string[];
}

function isUnquotedIdent(tok: LeanToken | undefined, value?: string): boolean {
  if (!tok || tok.kind !== "ident" || tok.hasQuotedSegment) return false;
  return value === undefined ? true : tok.canonical === value;
}

function currentNamespaceSegments(stack: readonly ScopeEntry[]): { canonical: string[]; syntax: string[] } {
  const canonical: string[] = [];
  const syntax: string[] = [];
  for (const entry of stack) {
    if (entry.kind === "namespace") {
      canonical.push(...entry.canonicalSegments);
      syntax.push(...entry.syntaxSegments);
    }
  }
  return { canonical, syntax };
}

function popScope(stack: ScopeEntry[], endName: string | null, line: number): void {
  if (stack.length === 0) {
    throw new LeanCheckError(`Unmatched 'end' at line ${line}`);
  }
  if (endName === null) {
    stack.pop();
    return;
  }
  const wanted = endName.split(".");
  let idx = wanted.length - 1;
  while (idx >= 0) {
    const top = stack[stack.length - 1];
    if (!top || top.kind === "mutual" || top.canonicalSegments.length === 0) {
      throw new LeanCheckError(`Mismatched 'end ${endName}' at line ${line}`);
    }
    const lastSeg = top.canonicalSegments[top.canonicalSegments.length - 1];
    if (lastSeg !== wanted[idx]) {
      throw new LeanCheckError(`Mismatched 'end ${endName}' at line ${line}`);
    }
    top.canonicalSegments.pop();
    top.syntaxSegments.pop();
    if (top.canonicalSegments.length === 0) {
      stack.pop();
    }
    idx--;
  }
}

function checkAttributeBlock(tokens: readonly LeanToken[], openIdx: number): number {
  let depth = 1;
  let expectingAttrName = true;
  let i = openIdx + 1;
  while (i < tokens.length && depth > 0) {
    const tok = tokens[i];
    if (!tok) break;
    if (tok.kind === "punct" && (tok.raw === "[" || tok.raw === "@[" || tok.raw === "(" || tok.raw === "{")) {
      depth++;
      expectingAttrName = false;
      i++;
      continue;
    }
    if (tok.kind === "punct" && (tok.raw === "]" || tok.raw === ")" || tok.raw === "}")) {
      depth--;
      if (depth === 0) return i;
      i++;
      continue;
    }
    if (depth === 1) {
      if (tok.kind === "punct" && tok.raw === ",") {
        expectingAttrName = true;
        i++;
        continue;
      }
      if (expectingAttrName) {
        if (tok.kind === "punct" && tok.raw === "-") {
          i++;
          continue;
        }
        if (isUnquotedIdent(tok, "local") || isUnquotedIdent(tok, "scoped")) {
          i++;
          continue;
        }
        if (tok.kind === "ident") {
          const segments = tok.canonical.split(".");
          for (const seg of segments) {
            if (FORBIDDEN_ATTRIBUTES.has(seg)) {
              throw new LeanCheckError(`Forbidden attribute '${tok.canonical}' at line ${tok.line}`);
            }
          }
          expectingAttrName = false;
        }
      }
    }
    i++;
  }
  throw new LeanCheckError(`Unterminated attribute block starting at line ${tokens[openIdx]?.line ?? 1}`);
}

function analyzeLeanSource(source: string, expectedLaws: number): AnalyzedSource {
  const tokens = lexLean(source);
  const scopeStack: ScopeEntry[] = [];
  const theorems: DeclaredTheorem[] = [];
  const commandLines: number[] = [];
  const theoremSet = new Set<string>();
  const embeddedAudits: EmbeddedAudit[] = [];
  const imports: string[] = [];

  let bracketDepth = 0;
  let pendingPrivate = false;
  let sawHeaderEnd = false;

  for (let i = 0; i < tokens.length; i++) {
    const tok = tokens[i];
    if (!tok) continue;

    // Diagnostic locations only: a later command ends the preceding theorem.
    if (bracketDepth === 0 && (tok.kind === "command" ||
        (isUnquotedIdent(tok) && COMMAND_START_KEYWORDS.has(tok.canonical)))) {
      commandLines.push(tok.line);
    }

    // 1. Global forbidden token checks (at any bracket depth).
    if (tok.kind === "command") {
      if (tok.raw !== "#print") {
        throw new LeanCheckError(`Forbidden Lean command '${tok.raw}' at line ${tok.line}`);
      }
      const next = tokens[i + 1];
      if (!isUnquotedIdent(next, "axioms")) {
        throw new LeanCheckError(
          `Forbidden Lean '#print' command at line ${tok.line}: only '#print axioms <theorem>' is permitted`,
        );
      }
      if (bracketDepth !== 0) {
        throw new LeanCheckError(`Unexpected '#print axioms' inside delimited expression at line ${tok.line}`);
      }
      const target = tokens[i + 2];
      if (!target || target.kind !== "ident" || target.line !== tok.line) {
        throw new LeanCheckError(`Malformed '#print axioms' command at line ${tok.line}: expected theorem identifier`);
      }
      embeddedAudits.push({
        rawTarget: target.raw,
        canonicalTarget: target.canonical,
        activeNamespace: currentNamespaceSegments(scopeStack).canonical,
        line: tok.line,
      });
      pendingPrivate = false;
      sawHeaderEnd = true;
      i += 2;
      continue;
    }

    if (tok.kind === "ident") {
      if (!tok.hasQuotedSegment && FORBIDDEN_KEYWORDS.has(tok.canonical)) {
        throw new LeanCheckError(`Forbidden Lean construct '${tok.canonical}' at line ${tok.line}`);
      }
      for (const seg of tok.canonical.split(".")) {
        if (FORBIDDEN_IDENT_SEGMENTS.has(seg)) {
          throw new LeanCheckError(`Forbidden Lean primitive '${tok.canonical}' at line ${tok.line}`);
        }
      }
      // Enforce set_option allowlist at any bracket depth (including `(set_option ... in ...)` term syntax).
      if (isUnquotedIdent(tok, "set_option")) {
        const optName = tokens[i + 1];
        const optVal = tokens[i + 2];
        if (!optName || optName.kind !== "ident" || optName.hasQuotedSegment || !optVal) {
          throw new LeanCheckError(`Malformed 'set_option' directive at line ${tok.line}`);
        }
        const allowedValues = ALLOWED_SET_OPTIONS.get(optName.canonical);
        if (!allowedValues || optVal.hasQuotedSegment || !allowedValues.has(optVal.canonical)) {
          throw new LeanCheckError(
            `Disallowed 'set_option ${optName.canonical} ${optVal.raw}' at line ${tok.line}`,
          );
        }
        pendingPrivate = false;
        sawHeaderEnd = true;
        i += 2;
        continue;
      }
    }

    // 2. Attribute blocks @[ ... ]
    if (tok.kind === "punct" && tok.raw === "@[") {
      i = checkAttributeBlock(tokens, i);
      continue;
    }

    // 3. Track bracket depth for () [] {}
    if (tok.kind === "punct") {
      if (tok.raw === "(" || tok.raw === "[" || tok.raw === "{") {
        bracketDepth++;
        pendingPrivate = false;
        continue;
      }
      if (tok.raw === ")" || tok.raw === "]" || tok.raw === "}") {
        if (bracketDepth > 0) bracketDepth--;
        continue;
      }
    }

    if (bracketDepth !== 0) {
      continue;
    }

    // 4. Command-level checks (bracketDepth === 0)
    if (isUnquotedIdent(tok, "import")) {
      const prev = tokens[i - 1];
      if (prev && (isUnquotedIdent(prev, "meta") || isUnquotedIdent(prev, "public"))) {
        throw new LeanCheckError(`Forbidden '${prev.canonical} import' at line ${tok.line}`);
      }
      if (sawHeaderEnd) {
        throw new LeanCheckError(`Unexpected 'import' after module header at line ${tok.line}`);
      }
      const modTok = tokens[i + 1];
      if (!modTok || modTok.kind !== "ident" || modTok.hasQuotedSegment || modTok.line !== tok.line) {
        throw new LeanCheckError(`Invalid import statement at line ${tok.line}`);
      }
      if (modTok.canonical === "all") {
        throw new LeanCheckError(`Forbidden 'import all' at line ${tok.line}`);
      }
      if (!ALLOWED_IMPORT_RE.test(modTok.canonical)) {
        throw new LeanCheckError(
          `Disallowed import '${modTok.raw}' at line ${tok.line}: only dependency-free Std/Init imports are allowed`,
        );
      }
      imports.push(modTok.canonical);
      pendingPrivate = false;
      i += 1;
      continue;
    }

    sawHeaderEnd = true;

    if (isUnquotedIdent(tok, "attribute")) {
      const next = tokens[i + 1];
      if (next && next.kind === "punct" && next.raw === "[") {
        i = checkAttributeBlock(tokens, i + 1);
        pendingPrivate = false;
        continue;
      }
    }

    if (isUnquotedIdent(tok, "namespace")) {
      const nsTok = tokens[i + 1];
      if (!nsTok || nsTok.kind !== "ident" || nsTok.line !== tok.line) {
        throw new LeanCheckError(`Malformed 'namespace' declaration at line ${tok.line}`);
      }
      scopeStack.push({
        kind: "namespace",
        canonicalSegments: nsTok.canonical.split("."),
        syntaxSegments: nsTok.raw.split("."),
      });
      pendingPrivate = false;
      i += 1;
      continue;
    }

    if (isUnquotedIdent(tok, "section")) {
      const next = tokens[i + 1];
      if (
        next &&
        next.kind === "ident" &&
        next.line === tok.line &&
        !(isUnquotedIdent(next) && COMMAND_START_KEYWORDS.has(next.canonical))
      ) {
        scopeStack.push({
          kind: "section",
          canonicalSegments: next.canonical.split("."),
          syntaxSegments: next.raw.split("."),
        });
        i += 1;
      } else {
        scopeStack.push({ kind: "section", canonicalSegments: [], syntaxSegments: [] });
      }
      pendingPrivate = false;
      continue;
    }

    if (isUnquotedIdent(tok, "mutual")) {
      scopeStack.push({ kind: "mutual", canonicalSegments: [], syntaxSegments: [] });
      pendingPrivate = false;
      continue;
    }

    if (isUnquotedIdent(tok, "end")) {
      const next = tokens[i + 1];
      if (
        next &&
        next.kind === "ident" &&
        next.line === tok.line &&
        !(isUnquotedIdent(next) && COMMAND_START_KEYWORDS.has(next.canonical))
      ) {
        popScope(scopeStack, next.canonical, tok.line);
        i += 1;
      } else {
        popScope(scopeStack, null, tok.line);
      }
      pendingPrivate = false;
      continue;
    }

    if (isUnquotedIdent(tok, "private")) {
      pendingPrivate = true;
      continue;
    }

    if (
      isUnquotedIdent(tok, "protected") ||
      isUnquotedIdent(tok, "noncomputable") ||
      isUnquotedIdent(tok, "unsafe") ||
      isUnquotedIdent(tok, "partial")
    ) {
      continue;
    }

    if (isUnquotedIdent(tok, "theorem")) {
      const nameTok = tokens[i + 1];
      if (!nameTok || nameTok.kind !== "ident") {
        throw new LeanCheckError(`Malformed 'theorem' declaration at line ${tok.line}`);
      }
      const isPrivate = pendingPrivate;
      pendingPrivate = false;

      if (!isPrivate) {
        let canonicalName: string;
        let leanSyntaxName: string;
        if (nameTok.raw.startsWith("_root_.")) {
          canonicalName = nameTok.canonical.slice("_root_.".length);
          leanSyntaxName = nameTok.raw.slice("_root_.".length);
        } else {
          const ns = currentNamespaceSegments(scopeStack);
          canonicalName = ns.canonical.length > 0 ? `${ns.canonical.join(".")}.${nameTok.canonical}` : nameTok.canonical;
          leanSyntaxName = ns.syntax.length > 0 ? `${ns.syntax.join(".")}.${nameTok.raw}` : nameTok.raw;
        }
        if (!canonicalName.startsWith("B2R.")) {
          throw new LeanCheckError(
            `Theorem '${canonicalName}' at line ${tok.line} must be declared inside namespace B2R`,
          );
        }
        if (theoremSet.has(canonicalName)) {
          throw new LeanCheckError(`Duplicate theorem declaration '${canonicalName}' at line ${tok.line}`);
        }
        theoremSet.add(canonicalName);
        theorems.push({ canonicalName, leanSyntaxName, line: tok.line });
      }
      i += 1;
      continue;
    }

    pendingPrivate = false;
  }

  if (theorems.length !== expectedLaws) {
    throw new LeanCheckError(
      `Expected ${expectedLaws} generated theorem(s) in namespace B2R, found ${theorems.length}` +
        (theorems.length > 0 ? ` (${theorems.map((t) => t.canonicalName).join(", ")})` : ""),
    );
  }

  const embeddedAuditByLine = new Map<number, string>();
  if (embeddedAudits.length > 0) {
    const seenEmbedded = new Set<string>();
    for (const audit of embeddedAudits) {
      let resolved: string | undefined;
      if (audit.rawTarget.startsWith("_root_.")) {
        const stripped = audit.canonicalTarget.slice("_root_.".length);
        if (theoremSet.has(stripped)) resolved = stripped;
      } else if (theoremSet.has(audit.canonicalTarget)) {
        resolved = audit.canonicalTarget;
      } else {
        for (let k = audit.activeNamespace.length; k >= 1; k--) {
          const candidate = `${audit.activeNamespace.slice(0, k).join(".")}.${audit.canonicalTarget}`;
          if (theoremSet.has(candidate)) {
            resolved = candidate;
            break;
          }
        }
      }
      if (!resolved) {
        throw new LeanCheckError(
          `Unexpected '#print axioms ${audit.rawTarget}' at line ${audit.line}: target is not a generated B2R theorem`,
        );
      }
      if (seenEmbedded.has(resolved)) {
        throw new LeanCheckError(`Repeated '#print axioms' audit for '${resolved}' at line ${audit.line}`);
      }
      seenEmbedded.add(resolved);
      embeddedAuditByLine.set(audit.line, resolved);
    }

    const missing = theorems.filter((t) => !seenEmbedded.has(t.canonicalName)).map((t) => t.canonicalName);
    if (missing.length > 0) {
      throw new LeanCheckError(`Missing embedded '#print axioms' audit for theorem(s): ${missing.join(", ")}`);
    }
  }

  return { theorems, commandLines, embeddedAuditByLine, imports };
}

function buildSanitizedEnv(
  baseEnv: Readonly<Record<string, string | undefined>>,
  leanPathDir?: string,
): Record<string, string> {
  const out: Record<string, string> = {};
  for (const [key, value] of Object.entries(baseEnv)) {
    if (value === undefined || STRIPPED_ENV_KEYS.has(key)) continue;
    out[key] = value;
  }
  out.TERM = "dumb";
  if (leanPathDir !== undefined) {
    out.LEAN_PATH = leanPathDir;
  }
  return out;
}

function resolveLeanOnPath(pathEnv: string | undefined): string {
  if (!pathEnv || pathEnv.trim() === "") {
    throw new LeanCheckError(
      `Pinned Lean ${PINNED_LEAN_VERSION} executable 'lean' not found: PATH is empty or unset`,
    );
  }
  const names = process.platform === "win32" ? ["lean.exe", "lean"] : ["lean"];
  for (const rawEntry of pathEnv.split(delimiter)) {
    const entry = rawEntry.trim();
    // Skip empty or relative PATH entries to prevent current-directory binary injection.
    if (entry === "" || !isAbsolute(entry)) continue;
    for (const name of names) {
      const candidate = join(entry, name);
      if (!existsSync(candidate)) continue;
      try {
        if (!statSync(candidate).isFile()) continue;
        accessSync(candidate, constants.X_OK);
        return candidate;
      } catch {
        continue;
      }
    }
  }
  throw new LeanCheckError(
    `Pinned Lean ${PINNED_LEAN_VERSION} executable 'lean' not found on PATH (do not auto-install; install Lean ${PINNED_LEAN_VERSION} locally)`,
  );
}

interface ExecResult {
  readonly stdout: string;
  readonly stderr: string;
  readonly exitCode: number;
  readonly signalCode: string | null;
}

async function runProcess(
  cmd: readonly string[],
  opts: {
    readonly cwd: string;
    readonly env: Record<string, string>;
    readonly deadline: number;
    readonly totalTimeoutMs: number;
    readonly label: string;
  },
): Promise<ExecResult> {
  const remainingMs = Math.ceil(opts.deadline - Date.now());
  if (remainingMs <= 0) {
    throw new LeanCheckError(`Lean check timed out after ${opts.totalTimeoutMs}ms before ${opts.label}`);
  }

  let child: ReturnType<typeof Bun.spawn>;
  try {
    child = Bun.spawn([...cmd], {
      cwd: opts.cwd,
      env: opts.env,
      stdin: "ignore",
      stdout: "pipe",
      stderr: "pipe",
      timeout: remainingMs,
      killSignal: "SIGKILL",
    });
  } catch (err) {
    const detail = err instanceof Error ? err.message : String(err);
    throw new LeanCheckError(`Failed to spawn Lean for ${opts.label}: ${detail}`);
  }

  let timedOut = false;
  const timer = setTimeout(() => {
    timedOut = true;
    try {
      child.kill("SIGKILL");
    } catch {
      // Child may already have exited.
    }
  }, remainingMs);

  try {
    const stdoutStream = child.stdout;
    const stderrStream = child.stderr;
    if (!stdoutStream || typeof stdoutStream === "number" || !stderrStream || typeof stderrStream === "number") {
      throw new LeanCheckError(`Failed to attach stdio pipes for ${opts.label}`);
    }
    const [stdout, stderr, exitCode] = await Promise.all([
      new Response(stdoutStream).text(),
      new Response(stderrStream).text(),
      child.exited,
    ]);
    if (timedOut || Date.now() > opts.deadline) {
      throw new LeanCheckError(`Lean check timed out after ${opts.totalTimeoutMs}ms during ${opts.label}`);
    }
    return {
      stdout,
      stderr,
      exitCode,
      signalCode: child.signalCode === null ? null : String(child.signalCode),
    };
  } finally {
    clearTimeout(timer);
  }
}

async function verifyLeanToolchain(
  leanBin: string,
  tmpDir: string,
  env: Record<string, string>,
  deadline: number,
  totalTimeoutMs: number,
): Promise<{ version: string; leanLibdir: string }> {
  const ver = await runProcess([leanBin, "--version"], {
    cwd: tmpDir,
    env,
    deadline,
    totalTimeoutMs,
    label: "version check",
  });
  if (ver.exitCode !== 0 || ver.signalCode !== null || ver.stderr.trim() !== "") {
    throw new LeanCheckError(
      `Lean --version failed (exit=${ver.exitCode}, signal=${ver.signalCode ?? "none"}): ${ver.stderr.trim() || ver.stdout.trim()}`,
    );
  }
  const verLines = ver.stdout.trim().split(/\r?\n/).filter((l) => l.trim().length > 0);
  const firstLine = verLines[0];
  if (verLines.length !== 1 || !firstLine) {
    throw new LeanCheckError(`Unexpected Lean --version output: ${ver.stdout.trim().slice(0, 200)}`);
  }
  const match = VERSION_LINE_RE.exec(firstLine);
  const detectedVersion = match?.[1];
  if (!detectedVersion) {
    throw new LeanCheckError(`Could not parse Lean version from '${firstLine}'`);
  }
  if (detectedVersion !== PINNED_LEAN_VERSION) {
    throw new LeanCheckError(
      `Lean version mismatch: expected pinned ${PINNED_LEAN_VERSION}, got ${detectedVersion} (${firstLine})`,
    );
  }

  const lib = await runProcess([leanBin, "--print-libdir"], {
    cwd: tmpDir,
    env,
    deadline,
    totalTimeoutMs,
    label: "libdir lookup",
  });
  if (lib.exitCode !== 0 || lib.signalCode !== null || lib.stderr.trim() !== "") {
    throw new LeanCheckError(
      `Lean --print-libdir failed (exit=${lib.exitCode}, signal=${lib.signalCode ?? "none"}): ${lib.stderr.trim()}`,
    );
  }
  const libLines = lib.stdout.trim().split(/\r?\n/).filter((l) => l.trim().length > 0);
  const libRaw = libLines[0];
  if (libLines.length !== 1 || !libRaw || !isAbsolute(libRaw)) {
    throw new LeanCheckError(`Unexpected Lean --print-libdir output: ${lib.stdout.trim().slice(0, 200)}`);
  }
  let leanLibdir: string;
  try {
    leanLibdir = realpathSync(libRaw);
    if (!statSync(leanLibdir).isDirectory()) {
      throw new Error("not a directory");
    }
  } catch {
    throw new LeanCheckError(`Lean --print-libdir is not an existing directory: ${libRaw}`);
  }
  return { version: detectedVersion, leanLibdir };
}

async function verifyLeanDeps(
  leanBin: string,
  tmpDir: string,
  b2rPath: string,
  leanLibdir: string,
  env: Record<string, string>,
  deadline: number,
  totalTimeoutMs: number,
): Promise<void> {
  const deps = await runProcess([leanBin, "--deps", "-R", tmpDir, b2rPath], {
    cwd: tmpDir,
    env,
    deadline,
    totalTimeoutMs,
    label: "dependency check",
  });
  if (deps.exitCode !== 0 || deps.signalCode !== null || deps.stderr.trim() !== "") {
    throw new LeanCheckError(
      `Lean --deps failed (exit=${deps.exitCode}, signal=${deps.signalCode ?? "none"}): ${deps.stderr.trim() || deps.stdout.trim()}`,
    );
  }
  for (const rawLine of deps.stdout.split(/\r?\n/)) {
    const depPath = rawLine.trim();
    if (depPath === "") continue;
    let resolvedDep: string;
    try {
      resolvedDep = realpathSync(depPath);
    } catch {
      throw new LeanCheckError(`Unresolvable Lean dependency path: ${depPath}`);
    }
    const rel = relative(leanLibdir, resolvedDep);
    const normalized = rel.split(sep).join("/");
    if (
      rel === "" ||
      isAbsolute(rel) ||
      normalized === ".." ||
      normalized.startsWith("../")
    ) {
      throw new LeanCheckError(`Injected or external Lean dependency outside toolchain libdir: ${depPath}`);
    }
    const allowedRel =
      normalized === "Init.olean" ||
      normalized === "Std.olean" ||
      normalized.startsWith("Init/") ||
      normalized.startsWith("Std/");
    if (!allowedRel) {
      throw new LeanCheckError(`Disallowed Lean dependency '${normalized}': only Init and Std are permitted`);
    }
  }
}

function buildInspectLeanScript(): string {
  return `import Lean

open Lean

private def isAllowedImport (m : Name) : Bool :=
  m == \`Init || m == \`Std ||
  m.getRoot == \`Init || m.getRoot == \`Std

private def forbiddenExtNames : List String := [
  "Lean.Parser.parserExtension",
  "Lean.Elab.macroAttribute",
  "Lean.Elab.Command.commandElabAttribute",
  "Lean.Elab.Term.termElabAttribute",
  "Lean.Elab.Tactic.tacticElabAttribute",
  "Lean.initFnExt",
  "Lean.externAttr",
  "Lean.Compiler.CSimp.ext",
  "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt"
]

private def hasAncestorIn (name : Name) (set : Std.HashSet Name) : Bool :=
  match name with
  | .str p _ => set.contains p || hasAncestorIn p set
  | .num p _ => set.contains p || hasAncestorIn p set
  | .anonymous => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := \`B2R }] {} (trustLevel := 0) (loadExts := false)
  let some modIdx := env.getModuleIdx? \`B2R
    | throw (IO.userError "module B2R not found in compiled environment")
  let modData := env.header.moduleData[modIdx.toNat]!

  let mut violations : Array String := #[]

  for imp in modData.imports do
    if !isAllowedImport imp.module then
      violations := violations.push s!"disallowed module import in B2R.olean: {imp.module}"

  for (extName, _) in modData.entries do
    let s := extName.toString
    if forbiddenExtNames.contains s then
      violations := violations.push s!"forbidden environment extension in B2R.olean: {s}"

  let mut safeInducts : Std.HashSet Name := {}
  let mut safeDefns : Std.HashSet Name := {}
  let mut safeAncestors : Std.HashSet Name := {}

  for i in [:modData.constNames.size] do
    let name := modData.constNames[i]!
    let cinfo := modData.constants[i]!
    match cinfo with
    | .inductInfo v =>
      if !v.isUnsafe then
        safeInducts := safeInducts.insert name
        safeAncestors := safeAncestors.insert name
    | .ctorInfo v =>
      if !v.isUnsafe then
        safeAncestors := safeAncestors.insert name
    | .defnInfo v =>
      if v.safety == .safe then
        safeDefns := safeDefns.insert name
        safeAncestors := safeAncestors.insert name
    | _ => pure ()

  let mut thmEntries : Array Json := #[]
  let mut publicTheorems : Array String := #[]

  for i in [:modData.constNames.size] do
    let name := modData.constNames[i]!
    let cinfo := modData.constants[i]!

    if !name.isInternal && name.getRoot != \`B2R then
      violations := violations.push s!"declaration outside namespace B2R: {name}"

    if isExtern env name then
      violations := violations.push s!"extern declaration forbidden: {name}"

    match Compiler.getImplementedBy? env name with
    | none => pure ()
    | some target =>
      let okCtorIdx := match name with
        | .str ind "ctorIdx" => safeInducts.contains ind && target == .str name "_impl"
        | _ => false
      if !okCtorIdx then
        violations := violations.push s!"implemented_by attribute forbidden on {name} -> {target}"

    match cinfo with
    | .axiomInfo _ =>
      violations := violations.push s!"axiom declaration forbidden: {name}"
    | .opaqueInfo _ =>
      violations := violations.push s!"opaque or partial declaration forbidden: {name}"
    | .quotInfo _ =>
      violations := violations.push s!"quotient primitive declaration forbidden: {name}"
    | .inductInfo v =>
      if v.isUnsafe then
        violations := violations.push s!"unsafe inductive declaration forbidden: {name}"
    | .ctorInfo v =>
      if v.isUnsafe then
        violations := violations.push s!"unsafe constructor declaration forbidden: {name}"
    | .recInfo v =>
      if v.isUnsafe then
        violations := violations.push s!"unsafe recursor declaration forbidden: {name}"
    | .defnInfo v =>
      match v.safety with
      | .safe => pure ()
      | .unsafe =>
        let okCtorIdxImpl := match name with
          | .str (.str ind "ctorIdx") "_impl" => safeInducts.contains ind
          | _ => false
        if !okCtorIdxImpl then
          violations := violations.push s!"unsafe definition forbidden: {name}"
      | .partial =>
        let okUnsafeRec := match name with
          | .str base "_unsafe_rec" => safeDefns.contains base
          | _ => false
        if !okUnsafeRec then
          violations := violations.push s!"partial definition forbidden: {name}"
    | .thmInfo _ =>
      if !name.isInternal && !hasAncestorIn name safeAncestors then
        publicTheorems := publicTheorems.push name.toString

    let (axs, _) ← (show CoreM (Array Name) from Lean.collectAxioms name).toIO
      { fileName := "<b2r-inspect>", fileMap := default } { env := env }
    let axStrs := axs.map (·.toString)
    for ax in axStrs do
      if ax != "propext" && ax != "Quot.sound" && ax != "Classical.choice" then
        violations := violations.push s!"disallowed axiom '{ax}' used by declaration '{name}'"
    match cinfo with
    | .thmInfo _ =>
      thmEntries := thmEntries.push (Json.mkObj [
        ("name", Json.str name.toString),
        ("axioms", Json.arr (axStrs.map Json.str))
      ])
    | _ => pure ()

  let report := Json.mkObj [
    ("violations", Json.arr (violations.map Json.str)),
    ("theorems", Json.arr thmEntries),
    ("publicTheorems", Json.arr (publicTheorems.map Json.str))
  ]
  IO.println report.compress
`;
}

interface InspectReport {
  readonly violations: readonly string[];
  readonly theoremAxioms: ReadonlyMap<string, readonly string[]>;
  readonly publicTheorems: readonly string[];
}

function parseInspectReport(stdout: string): InspectReport {
  const lines = stdout.trim().split(/\r?\n/).filter((l) => l.trim().length > 0);
  const line = lines[0];
  if (lines.length !== 1 || !line) {
    throw new LeanCheckError(`Unexpected kernel inspection output: ${stdout.trim().slice(0, 200)}`);
  }
  let parsed: unknown;
  try {
    parsed = JSON.parse(line);
  } catch {
    throw new LeanCheckError(`Invalid JSON from kernel inspection: ${line.slice(0, 200)}`);
  }
  if (!isRecord(parsed)) {
    throw new LeanCheckError("Kernel inspection report must be a JSON object");
  }
  const violations = readStringArrayField(parsed, "violations", "kernel inspection");
  const publicTheorems = readStringArrayField(parsed, "publicTheorems", "kernel inspection");
  const rawTheorems = parsed.theorems;
  if (!Array.isArray(rawTheorems)) {
    throw new LeanCheckError("Invalid kernel inspection: missing 'theorems' array");
  }
  const theoremAxioms = new Map<string, readonly string[]>();
  for (const entry of rawTheorems) {
    if (!isRecord(entry)) {
      throw new LeanCheckError("Invalid kernel inspection theorem entry");
    }
    const name = readStringField(entry, "name", "kernel inspection theorem");
    const axioms = readStringArrayField(entry, "axioms", "kernel inspection theorem");
    if (theoremAxioms.has(name)) {
      throw new LeanCheckError(`Duplicate theorem '${name}' in kernel inspection report`);
    }
    theoremAxioms.set(name, [...new Set(axioms)].sort());
  }
  return { violations, theoremAxioms, publicTheorems };
}

function sameStringList(a: readonly string[], b: readonly string[]): boolean {
  return a.length === b.length && a.every((v, idx) => v === b[idx]);
}

function verifyRealPathMatches(reportedPath: string, expectedRealPath: string, ctx: string): void {
  let resolved: string;
  try {
    resolved = realpathSync(reportedPath);
  } catch {
    throw new LeanCheckError(`Unresolvable fileName '${reportedPath}' in Lean ${ctx} diagnostic`);
  }
  if (resolved !== expectedRealPath) {
    throw new LeanCheckError(
      `Injected or unexpected file path '${reportedPath}' in Lean ${ctx} diagnostic (expected ${expectedRealPath})`,
    );
  }
}

function clipDiagnostic(text: string, limit: number): string {
  return text.length <= limit ? text : `${text.slice(0, limit - 1)}…`;
}

function formatElaborationError({ line, data }: LeanDiagnostic, source: AnalyzedSource): string {
  const command = source.commandLines.findLast((start) => start <= line);
  const theorem = source.embeddedAuditByLine.get(line) ??
    source.theorems.find((t) => t.line === command)?.canonicalName;
  const location = theorem ? `line ${line} (theorem '${clipDiagnostic(theorem, 160)}')` : `line ${line}`;

  // A long local context can push the first goal out of a prefix-only excerpt.
  // Keep the headline and case, then the hypotheses nearest that goal.
  const goal = data.indexOf("\n⊢");
  const excerpt = data.length > 1024 && goal > 768
    ? `${data.slice(0, 128)}…\n…${data.slice(goal - 384)}`
    : data;
  return `${location}: ${clipDiagnostic(excerpt, 1024)}`;
}

export async function checkLean(
  source: string,
  expectedLaws: number,
  options?: CheckLeanOptions,
): Promise<LeanCheckResult> {
  if (typeof source !== "string" || source.trim() === "") {
    throw new LeanCheckError("Lean source must be a non-empty string");
  }
  if (source.includes("\0")) {
    throw new LeanCheckError("Lean source must not contain NUL bytes");
  }
  if (typeof expectedLaws !== "number" || !Number.isSafeInteger(expectedLaws) || expectedLaws < 0) {
    throw new LeanCheckError(`expectedLaws must be a non-negative safe integer, got ${String(expectedLaws)}`);
  }
  const timeoutMs = options?.timeoutMs ?? DEFAULT_LEAN_TIMEOUT_MS;
  if (typeof timeoutMs !== "number" || !Number.isFinite(timeoutMs) || timeoutMs <= 0) {
    throw new LeanCheckError(`timeoutMs must be a positive finite number, got ${String(timeoutMs)}`);
  }

  const deadline = Date.now() + timeoutMs;
  const baseEnv: Readonly<Record<string, string | undefined>> = options?.env ?? process.env;
  const leanBin = resolveLeanOnPath(baseEnv.PATH);

  const tmpDir = realpathSync(mkdtempSync(join(tmpdir(), "b2r-lean-check-")));
  try {
    const cleanEnv = buildSanitizedEnv(baseEnv);
    const { version, leanLibdir } = await verifyLeanToolchain(leanBin, tmpDir, cleanEnv, deadline, timeoutMs);

    const analyzed = analyzeLeanSource(source, expectedLaws);

    const b2rPath = join(tmpDir, "B2R.lean");
    const oleanPath = join(tmpDir, "B2R.olean");
    writeFileSync(b2rPath, source, { encoding: "utf8", mode: 0o600 });
    const b2rRealPath = realpathSync(b2rPath);

    await verifyLeanDeps(leanBin, tmpDir, b2rPath, leanLibdir, cleanEnv, deadline, timeoutMs);

    const buildRes = await runProcess(
      [
        leanBin,
        "--json",
        "-D",
        "warn.sorry=true",
        "-D",
        "debug.skipKernelTC=false",
        "-D",
        "debug.proofAsSorry=false",
        "-D",
        "debug.byAsSorry=false",
        "-D",
        "debug.terminalTacticsAsSorry=false",
        "-R",
        tmpDir,
        "-o",
        oleanPath,
        b2rPath,
      ],
      {
        cwd: tmpDir,
        env: cleanEnv,
        deadline,
        totalTimeoutMs: timeoutMs,
        label: "B2R.lean elaboration",
      },
    );

    const buildDiagnostics = parseLeanJsonDiagnostics(buildRes.stdout, "B2R.lean");
    const errors: LeanDiagnostic[] = [];
    const badWarnings: string[] = [];
    const embeddedAudits = new Map<number, ParsedAxiomLine>();

    for (const diag of buildDiagnostics) {
      verifyRealPathMatches(diag.fileName, b2rRealPath, "B2R.lean");
      if (diag.severity === "error") {
        errors.push(diag);
      } else if (diag.severity === "warning") {
        if (diag.kind === "hasSorry" || /\bsorry\b/i.test(diag.data)) {
          badWarnings.push(`line ${diag.line} (${diag.kind || "warning"}): ${diag.data}`);
        } else if (!BENIGN_LINTER_WARNING_KINDS.has(diag.kind)) {
          badWarnings.push(`line ${diag.line} (${diag.kind || "warning"}): ${diag.data}`);
        }
      } else if (diag.severity === "information") {
        const expectedTarget = analyzed.embeddedAuditByLine.get(diag.line);
        if (!expectedTarget) {
          throw new LeanCheckError(
            `Unexpected Lean information message at line ${diag.line}: ${diag.data.slice(0, 200)}`,
          );
        }
        if (embeddedAudits.has(diag.line)) {
          throw new LeanCheckError(`Duplicate Lean audit message at B2R.lean line ${diag.line}`);
        }
        const parsed = parsePrintAxiomsOutput(diag.data);
        if (!parsed || parsed.theoremName !== expectedTarget) {
          throw new LeanCheckError(
            `Malformed embedded '#print axioms' output at line ${diag.line} (expected '${expectedTarget}'): ${diag.data}`,
          );
        }
        embeddedAudits.set(diag.line, parsed);
      } else {
        throw new LeanCheckError(`Unexpected Lean diagnostic severity '${diag.severity}' at line ${diag.line}`);
      }
    }

    if (buildRes.signalCode !== null) {
      throw new LeanCheckError(`Lean elaboration terminated by signal ${buildRes.signalCode}`);
    }
    if (buildRes.stderr.trim() !== "") {
      throw new LeanCheckError(`Lean elaboration wrote to stderr: ${buildRes.stderr.trim()}`);
    }
    // Lean can recover from a failed proof with sorryAx. Validate the entire
    // diagnostic stream above, but report the cause before auditing dependencies.
    if (errors.length > 0) {
      const details = errors.sort((a, b) => a.line - b.line).slice(0, 3)
        .map((diag) => formatElaborationError(diag, analyzed));
      if (errors.length > details.length) details.push(`… ${errors.length - details.length} more error(s)`);
      throw new LeanCheckError(`Lean elaboration failed:\n${details.join("\n")}`);
    }
    for (const { theoremName, axioms } of embeddedAudits.values()) {
      validateAxiomList(theoremName, axioms);
    }
    if (buildRes.exitCode !== 0) {
      throw new LeanCheckError(`Lean elaboration failed:\nLean exited with status ${buildRes.exitCode}`);
    }
    if (badWarnings.length > 0) {
      throw new LeanCheckError(`Lean proof-gap or disallowed warning(s):\n${badWarnings.join("\n")}`);
    }
    if (embeddedAudits.size !== analyzed.embeddedAuditByLine.size) {
      throw new LeanCheckError(
        `Embedded '#print axioms' count mismatch: expected ${analyzed.embeddedAuditByLine.size}, observed ${embeddedAudits.size}`,
      );
    }
    if (!existsSync(oleanPath)) {
      throw new LeanCheckError("Lean exited cleanly without producing B2R.olean");
    }

    // Independent verification pass:
    // 1. Inspect B2R.olean directly via Lean.importModules (trustLevel=0, loadExts=false).
    // 2. Run independent `#print axioms` for every distinct generated theorem in a separate Audit.lean.
    const auditEnv = buildSanitizedEnv(baseEnv, tmpDir);
    const inspectPath = join(tmpDir, "Inspect.lean");
    writeFileSync(inspectPath, buildInspectLeanScript(), { encoding: "utf8", mode: 0o600 });

    const inspectPromise = runProcess([leanBin, "--run", inspectPath], {
      cwd: tmpDir,
      env: auditEnv,
      deadline,
      totalTimeoutMs: timeoutMs,
      label: "kernel environment inspection",
    });

    let auditPath: string | null = null;
    let auditRealPath: string | null = null;
    const expectedAuditByLine = new Map<number, DeclaredTheorem>();
    let auditPromise: Promise<ExecResult> | null = null;

    if (analyzed.theorems.length > 0) {
      const auditLines: string[] = ["import B2R", ""];
      for (const thm of analyzed.theorems) {
        const lineNum = auditLines.length + 1;
        expectedAuditByLine.set(lineNum, thm);
        auditLines.push(`#print axioms ${thm.leanSyntaxName}`);
      }
      auditPath = join(tmpDir, "Audit.lean");
      writeFileSync(auditPath, `${auditLines.join("\n")}\n`, { encoding: "utf8", mode: 0o600 });
      auditRealPath = realpathSync(auditPath);
      auditPromise = runProcess([leanBin, "--json", "-R", tmpDir, auditPath], {
        cwd: tmpDir,
        env: auditEnv,
        deadline,
        totalTimeoutMs: timeoutMs,
        label: "independent #print axioms audit",
      });
    }

    const [inspectRes, auditRes] = await Promise.all([
      inspectPromise,
      auditPromise ?? Promise.resolve(null),
    ]);

    if (inspectRes.exitCode !== 0 || inspectRes.signalCode !== null || inspectRes.stderr.trim() !== "") {
      throw new LeanCheckError(
        `Kernel environment inspection failed (exit=${inspectRes.exitCode}, signal=${inspectRes.signalCode ?? "none"}): ${inspectRes.stderr.trim() || inspectRes.stdout.trim()}`,
      );
    }

    const inspectReport = parseInspectReport(inspectRes.stdout);
    if (inspectReport.violations.length > 0) {
      throw new LeanCheckError(`Kernel safety audit rejected B2R:\n${inspectReport.violations.join("\n")}`);
    }

    const expectedNameSet = new Set(analyzed.theorems.map((t) => t.canonicalName));
    for (const thm of analyzed.theorems) {
      if (!inspectReport.theoremAxioms.has(thm.canonicalName)) {
        throw new LeanCheckError(
          `Expected theorem '${thm.canonicalName}' is missing or not a theorem in compiled B2R.olean`,
        );
      }
    }
    for (const pubThm of inspectReport.publicTheorems) {
      if (!expectedNameSet.has(pubThm)) {
        throw new LeanCheckError(
          `Unexpected unaudited public theorem '${pubThm}' found in compiled B2R.olean`,
        );
      }
    }

    const allTheoremAxioms = new Set<string>();
    const auditedTheorems = new Set<string>();

    if (auditRes !== null && auditRealPath !== null) {
      if (auditRes.exitCode !== 0 || auditRes.signalCode !== null || auditRes.stderr.trim() !== "") {
        throw new LeanCheckError(
          `Independent #print axioms audit failed (exit=${auditRes.exitCode}, signal=${auditRes.signalCode ?? "none"}): ${auditRes.stderr.trim() || auditRes.stdout.trim()}`,
        );
      }
      const auditDiagnostics = parseLeanJsonDiagnostics(auditRes.stdout, "Audit.lean");
      const seenAuditLines = new Set<number>();

      for (const diag of auditDiagnostics) {
        verifyRealPathMatches(diag.fileName, auditRealPath, "Audit.lean");
        if (diag.severity !== "information") {
          throw new LeanCheckError(
            `Unexpected ${diag.severity} diagnostic in Audit.lean line ${diag.line}: ${diag.data}`,
          );
        }
        const expectedThm = expectedAuditByLine.get(diag.line);
        if (!expectedThm) {
          throw new LeanCheckError(
            `Unexpected '#print axioms' output at Audit.lean line ${diag.line}: ${diag.data}`,
          );
        }
        if (seenAuditLines.has(diag.line)) {
          throw new LeanCheckError(
            `Repeated '#print axioms' output for '${expectedThm.canonicalName}' at Audit.lean line ${diag.line}`,
          );
        }
        seenAuditLines.add(diag.line);

        const parsed = parsePrintAxiomsOutput(diag.data);
        if (!parsed) {
          throw new LeanCheckError(
            `Unparseable '#print axioms' output for '${expectedThm.canonicalName}': ${diag.data}`,
          );
        }
        if (parsed.theoremName !== expectedThm.canonicalName) {
          throw new LeanCheckError(
            `Audit target mismatch at Audit.lean line ${diag.line}: expected '${expectedThm.canonicalName}', got '${parsed.theoremName}'`,
          );
        }
        if (auditedTheorems.has(parsed.theoremName)) {
          throw new LeanCheckError(`Repeated audit for theorem '${parsed.theoremName}'`);
        }
        const validatedAxioms = validateAxiomList(parsed.theoremName, parsed.axioms);
        const inspectAxioms = inspectReport.theoremAxioms.get(parsed.theoremName);
        if (!inspectAxioms || !sameStringList(validatedAxioms, inspectAxioms)) {
          throw new LeanCheckError(
            `Axiom mismatch for '${parsed.theoremName}' between #print axioms ([${validatedAxioms.join(", ")}]) and kernel inspection ([${(inspectAxioms ?? []).join(", ")}])`,
          );
        }
        auditedTheorems.add(parsed.theoremName);
        for (const ax of validatedAxioms) {
          allTheoremAxioms.add(ax);
        }
      }

      if (seenAuditLines.size !== expectedAuditByLine.size) {
        const missing = [...expectedAuditByLine.entries()]
          .filter(([lineNum]) => !seenAuditLines.has(lineNum))
          .map(([, thm]) => thm.canonicalName);
        throw new LeanCheckError(`Missing independent '#print axioms' output for: ${missing.join(", ")}`);
      }
    }

    if (auditedTheorems.size !== expectedLaws) {
      throw new LeanCheckError(
        `Audited theorem count mismatch: expected ${expectedLaws}, audited ${auditedTheorems.size}`,
      );
    }

    return {
      version,
      checked: auditedTheorems.size,
      axioms: [...allTheoremAxioms].sort(),
    };
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
}
