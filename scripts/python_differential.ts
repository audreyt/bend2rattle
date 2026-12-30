// not Bend: the Python side of differential.ts --python. It drives fresh
// python/kernel.py modules, and counts what was compared and what was not.
import { join } from "node:path";
import type { IrAdt, IrDef, IrModule, IrType } from "../src/ir.ts";
import { pythonCommand, pythonPath } from "../src/python.ts";
import { Bend2RattleUnsupportedError } from "../src/unsupported.ts";
import { isProof, runtimeTag } from "../src/wasm.ts";

/** Why a probe is outside the comparison. That is neither a pass nor a failure. */
export interface Exclusion {
  readonly kind: "proof only" | "refused before both backends" | "not callable from JavaScript";
  readonly reason: string;
}

/** What became of each row. Every row is in exactly one of the last five counts. */
export interface Rows {
  readonly rows: number;
  readonly agreed: number;
  readonly different: number;
  /** Bend stopped, and Python refused as well. There is no answer to compare. */
  readonly stopped: number;
  /** Python refused, and Bend's checker confirmed that no Python value has the answer. */
  readonly unrepresentable: number;
  /** No answer from Python, or nothing to compare it with. It never counts as a pass. */
  readonly unchecked: number;
}

/** One eligible probe: JavaScript can call it in the Wasm module. */
export interface Compared extends Rows {
  /** What Bend's side was: its own JavaScript, its checker, or neither could run the probe. */
  readonly oracle: "javascript" | "checker" | "none";
  /** The rows on which Bend stopped, whatever Python did there and also if it has no module. */
  readonly stops: number;
  /** What the emitter does not support, if there is no Python module. */
  readonly missing?: string;
}

interface Verdict extends Rows { readonly problem?: string }
/** A second check after Bend has judged the rows. JS and Python cannot
 * represent an unbalanced Array. Do not accept any other exception for it.
 * Where Bend stopped (48-bit Nat), Wasm can continue: no result to compare. */
export function checkHost(wasm: readonly string[], python: readonly (string | undefined)[], bend: readonly string[]): string | undefined {
  if (wasm.length !== python.length) return `Wasm returned ${wasm.length} answers for ${python.length} Python calls`;
  const unequal = "the answer has an Array whose halves differ in length";
  for (const [i, answer] of wasm.entries()) {
    if (bend[i]?.startsWith("STOPPED ")) continue;
    if (answer === `FAILED ${unequal}` && python[i] === `RAISED ValueError: ${unequal}`) continue;
    if (answer !== python[i] || answer.startsWith("FAILED ") || answer.startsWith("STOPPED ")) {
      return `case ${i}: Wasm ${answer.slice(0, 160)}, Python ${python[i]?.slice(0, 160)}`;
    }
  }
}


/** The answers of one Python process, by row, and what went wrong if some are not there. */
interface PythonRun { readonly answers: readonly (string | undefined)[]; readonly problem?: string }

const messageOf = (error: unknown): string => (error instanceof Error ? error.message : String(error));

/**
 * The reason, if structural mode refuses a program for every backend: with its own error, or because of a ?hole.
 * Any other error is a failure of the translator or of this harness, and has to be reported as one.
 */
export function refusal(error: unknown): string | undefined {
  if (error instanceof Bend2RattleUnsupportedError) return error.message;
  return error instanceof Error && error.message.startsWith("Bend input contains unresolved holes") ? error.message : undefined;
}

/** What the Python emitter said it cannot do, without the name of the definition, so that equal reasons can be counted. */
export function missingFeature(error: unknown): string {
  const prefix = error instanceof Bend2RattleUnsupportedError ? `[Bend2Rattle unsupported] ${error.context}: ` : "";
  return prefix ? messageOf(error).slice(prefix.length) : `the emitter failed: ${error}`;
}

const reference = (type: IrType): readonly [string, string] => [type.kind, type.kind === "Adt" ? type.name : ""];

/** The types that an answer can hold, as the driver needs them to print it. */
function answerTypes(root: IrType, ir: IrModule) {
  const table = new Map<string, { view: string; ctors: Record<string, (readonly [string, readonly [string, string]])[]> }>();
  const visit = (type: IrType): void => {
    if (type.kind !== "Adt" || table.has(type.name)) return;
    const adt = ir.adtByName.get(type.name);
    if (!adt) throw new Error(`unknown type ${type.name}`);
    if (adt.given || adt.handle || adt.empty || adt.union) throw new Error(`JavaScript can call the probe, but ${adt.fullName} has no value outside`);
    const view = isProof(adt) ? "proof" : adt.fullName === "String" ? "text" : adt.fullName === "Array" ? "array" : "data";
    table.set(type.name, { view, ctors: Object.fromEntries(adt.ctors.map((c) => [runtimeTag(c.fullName), c.fields.map((f) => [f.name, reference(f.type)] as const)])) });
    for (const ctor of adt.ctors) for (const field of ctor.fields) visit(field.type);
  };
  visit(root);
  return Object.fromEntries(table);
}

// Prints what JS_SHOW in differential.ts prints for the same value. The shape
// has to be exactly that of the Python ABI: True is no Nat, a float has to be
// rounded to binary32, and a dict has its tag and its fields and nothing else.
const DRIVER = `import json, runpy, struct, sys
if sys.version_info < (3, 9):
    raise RuntimeError('Python 3.9+ required')
sys.stdout.reconfigure(encoding='utf-8', newline='\\n')


class Shape(Exception):
    pass


def f32(bits):
    return struct.unpack('<f', struct.pack('<I', bits))[0]


def wrong(wanted, value):
    return Shape('not ' + wanted + ': ' + type(value).__name__ + ' ' + repr(value)[:80])


def show_f32(x):
    if type(x) is not float:
        raise wrong('an F32', x)
    if x != x:
        if struct.pack('<d', x) != struct.pack('<Q', 0x7ff8 << 48):
            raise Shape('not the canonical NaN: ' + struct.pack('>d', x).hex())
        return 'nan'
    try:
        bits = struct.pack('<f', x)
    except OverflowError:
        raise wrong('rounded to binary32', x)
    if struct.unpack('<f', bits)[0] != x:
        raise wrong('rounded to binary32', x)
    return str(struct.unpack('<I', bits)[0])


def scalar(code):
    return 0 <= code <= 0x10ffff and not 0xd800 <= code <= 0xdfff


def show_scalar(kind, x):
    if kind == 'F32':
        return show_f32(x)
    if kind == 'Bool':
        if type(x) is not bool:
            raise wrong('a Bool', x)
        return 'true' if x else 'false'
    fits = {'Nat': lambda: 0 <= x < 1 << 48, 'U32': lambda: 0 <= x < 1 << 32, 'Char': lambda: scalar(x)}[kind]
    if type(x) is not int or not fits():
        raise wrong('a ' + kind, x)
    return str(x)


def show(root, answer):
    # With a stack of its own, so that a long list is no reason to stop.
    out, todo = [], [(root, answer)]
    while todo:
        item = todo.pop()
        if type(item) is str:
            out.append(item)
            continue
        (kind, name), x = item
        if kind != 'Adt':
            out.append(show_scalar(kind, x))
            continue
        view, ctors = TYPES[name]['view'], TYPES[name]['ctors']
        if view == 'proof':
            if x is not None:
                raise wrong('a proof', x)
            out.append('EqProof.Shown()')
        elif view == 'text':
            if type(x) is not str or not all(scalar(ord(c)) for c in x):
                raise wrong('a String', x)
            out.append(''.join('SCon(' + str(ord(c)) + ',' for c in x) + 'SNil()' + ',)' * len(x))
        elif view == 'array':
            if type(x) is not list or not x or len(x) & (len(x) - 1):
                raise wrong('an Array of 1, 2, 4, 8, ... items', x)
            half = len(x) // 2
            if half:
                parts = ['ANode(', ((kind, name), x[:half]), ',', ((kind, name), x[half:]), ',)']
            else:
                parts = ['ALeaf('] + [part for _, field in ctors['ALeaf'] for part in ((field, x[0]), ',')] + [')']
            todo.extend(reversed(parts))
        else:
            fields = ctors.get(x.get('$')) if type(x) is dict and type(x.get('$')) is str else None
            if fields is None or set(x) != {'$'} | {field for field, _ in fields}:
                raise wrong('a ' + name, x)
            parts = [x['$'] + '('] + [part for field, of in fields for part in ((of, x[field]), ',')] + [')']
            todo.extend(reversed(parts))
    return ''.join(out)


def mutable(root, inputs=None):
    found, todo = set(), [root]
    while todo:
        x = todo.pop()
        if type(x) in (list, dict):
            if inputs is not None:
                if id(x) in inputs:
                    raise Shape("the answer shares a mutable value with the arguments")
                if id(x) in found:
                    raise Shape("two output positions share a mutable value")
            found.add(id(x))
            todo.extend(x.values() if type(x) is dict else x)
    return found


def said(text):
    return json.dumps(str(text))[1:-1]


def call(row, args):
    before = repr(args)
    try:
        answer = FUNCTIONS[ENTRY](*args)
    except Exception as error:
        line = 'RAISED ' + type(error).__name__ + ': ' + said(error)
    else:
        try:
            line = show(ANSWER, answer)
            mutable(answer, mutable(args))
        except Shape as error:
            line = 'FAILED ' + said(error)
    if repr(args) != before:
        line = 'FAILED the call changed its arguments'
    print(row, line, flush=True)


FUNCTIONS = runpy.run_path(sys.argv[1])['FUNCTIONS']
`;

/** The script that calls the kernel. It has the inputs, but never what Bend answers. */
export function pythonDriver(ir: IrModule, probe: IrDef, rows: readonly (readonly (string | undefined)[])[]): string {
  // JSON in a JSON string is a literal in Python too.
  const data = (value: unknown) => `json.loads(${JSON.stringify(JSON.stringify(value))})`;
  const calls = rows.map((row, i) => {
    const at = row.indexOf(undefined);
    if (at >= 0) throw new Error(`no Python value to pass for ${probe.params[at]?.name}`);
    return `call(${i}, [${row.join(", ")}])`;
  });
  return `# not Bend: calls one generated kernel through the Python ABI.\n${DRIVER}` +
    `ENTRY = ${JSON.stringify(probe.shortName)}\nANSWER = ${data(reference(probe.returnType))}\nTYPES = ${data(answerTypes(probe.returnType, ir))}\n${calls.join("\n")}\n`;
}

/** The interpreter of this run, for the report. */
export function pythonVersion(): string {
  const exe = Bun.which(pythonCommand());
  if (!exe) throw new Error(`there is no ${pythonCommand()}. Set B2R_PYTHON to a Python 3.9+ interpreter`);
  const child = Bun.spawnSync([exe, "-I", "-S", "-B", "-c", "import sys; print(sys.implementation.name + '-' + '.'.join(map(str, sys.version_info[:3])))"], { timeout: 20_000 });
  const version = child.stdout.toString().trim();
  if (!child.success || !/^\w+-\d+\.\d+\.\d+$/.test(version)) throw new Error(`${exe} does not run: ${child.stderr.toString().trim().slice(0, 200)}`);
  const [major = 0, minor = 0] = version.split("-")[1]!.split(".").map(Number);
  if (major < 3 || (major === 3 && minor < 9)) throw new Error(`${exe} is ${version}, and python/kernel.py needs Python 3.9 or later`);
  return version;
}

/** Run driver.py on the kernel in this directory, in a fresh process without the user's packages or environment. */
export async function runPython(at: string, rows: number, timeout = 20_000): Promise<PythonRun> {
  const exe = Bun.which(pythonCommand());
  if (!exe) return { answers: [], problem: `there is no ${pythonCommand()}` };
  const started = performance.now();
  const child = Bun.spawn([exe, "-I", "-S", "-B", "driver.py", join(at, pythonPath)],
    { cwd: at, env: process.env, stdin: "ignore", stdout: "pipe", stderr: "pipe", timeout, killSignal: "SIGKILL" });
  const [out, err, code] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited]);
  const answers: string[] = [];
  // The last piece is what comes after the last whole line.
  const lines = out.split("\n");
  for (const line of lines.slice(0, -1)) {
    const [row, answer] = [/^\d+(?= )/.exec(line)?.[0], line.slice(line.indexOf(" ") + 1)];
    if (row !== String(answers.length)) return { answers, problem: `Python printed ${JSON.stringify(line.slice(0, 120))} instead of answer ${answers.length}` };
    answers.push(answer);
  }
  const next = `at case ${answers.length} of ${rows}`;
  if (code !== 0) {
    if (child.signalCode === "SIGKILL" && performance.now() - started >= timeout) return { answers, problem: `Python timeout after ${timeout / 1000} s, ${next}` };
    return { answers, problem: `Python ended with ${child.signalCode ?? `code ${code}`} ${next}: ${err.trim().split("\n").at(-1)!.slice(0, 200)}` };
  }
  return answers.length === rows && lines.at(-1) === "" ? { answers } : { answers, problem: `${answers.length} answers from Python for ${rows} inputs` };
}

/** How a kernel says no. Any other exception is a mistake in the module, also where Bend stops. */
const refuses = (answer: string): boolean => /^RAISED (OverflowError|ValueError): /.test(answer);

/** Two answers from a little before they part, so that long ones still show the difference. */
export function contrast(bend: string, python: string): string {
  let at = 0;
  while (at < bend.length && bend[at] === python[at]) at++;
  const from = Math.max(bend.length, python.length) <= 120 ? 0 : Math.max(0, at - 40);
  const cut = (text: string) => `${from ? `[${from}]…` : ""}${text.slice(from, from + 120)}${text.length > from + 120 ? "…" : ""}`;
  return `Bend ${cut(bend)}, Python ${cut(python)}`;
}

/** Compare each answer of Python with that of Bend's own JavaScript. */
export function judge(inputs: readonly string[], wanted: readonly string[], actual: readonly (string | undefined)[]): Verdict {
  const count = { agreed: 0, different: 0, stopped: 0, unrepresentable: 0, unchecked: 0 };
  let problem = wanted.length > inputs.length ? `${wanted.length} answers from Bend for ${inputs.length} inputs` : undefined;
  for (const [i, input] of inputs.entries()) {
    const [bend, python] = [wanted[i], actual[i]];
    const say = (what: string) => { problem ??= `case ${i} (${input.slice(0, 160)}): ${what}`; };
    if (bend === undefined || bend.startsWith("FAILED ")) {
      count.unchecked++;
      say(bend === undefined ? "no answer from Bend" : `cannot read the answer of Bend: ${bend.slice(0, 160)}`);
    } else if (python === undefined) {
      count.unchecked++;
      say("no answer from Python");
    } else if (bend.startsWith("STOPPED ") ? refuses(python) : bend === python) {
      count[bend.startsWith("STOPPED ") ? "stopped" : "agreed"]++;
    } else {
      count.different++;
      say(contrast(bend, python));
    }
  }
  return { rows: inputs.length, ...count, ...(problem !== undefined && { problem }) };
}

const isPair = (adt: IrAdt): boolean => adt.ctors.length === 1 && adt.ctors[0]!.fullName === "Tuple" && adt.ctors[0]!.fields.length === 2;

/** Bend's name for a type, if it is one that `fits` can take apart. */
function bendType(type: IrType, ir: IrModule): string | undefined {
  if (type.kind !== "Adt") return type.kind;
  const adt = ir.adtByName.get(type.name)!;
  if (adt.fullName !== "Array" && !isPair(adt)) return;
  const parts = adt.ctors[0]!.fields.map((f) => bendType(f.type, ir));
  if (parts.includes(undefined)) return;
  return isPair(adt) ? `(${parts.join(" & ")})` : `Array<${parts[0]}>`;
}

/**
 * A Bend program that says whether the halves of each Array in an answer are equally long. A Python list, as an Array of
 * JavaScript, has no way to show others. There is none for a type that has more in it than numbers, arrays of them and pairs.
 */
function fits(root: IrType, ir: IrModule): { readonly source: string; readonly test: string } | undefined {
  const defs: string[] = [];
  const test = (type: IrType, x: string): string | undefined => {
    if (type.kind !== "Adt") return "True{}";
    const [adt, name] = [ir.adtByName.get(type.name)!, bendType(type, ir)];
    if (name === undefined) return;
    if (adt.fullName === "Array") {
      const item = adt.ctors[0]!.fields[0]!.type;
      return item.kind === "Adt" ? undefined : `Nat.is_gt(b2r_depth(${item.kind}, ${x}), 0n)`;
    }
    const [first, second] = adt.ctors[0]!.fields.map((f, i) => test(f.type, "ab"[i]!));
    if (first === undefined || second === undefined) return;
    defs.push(`def b2r_fits${defs.length}(p: ${name}) -> Bool:\n  (a, b) = p\n  Bool.and(${first}, ${second})\n`);
    return `b2r_fits${defs.length - 1}(${x})`;
  };
  const found = test(root, "$");
  return found === undefined ? undefined : { test: found, source: `
def b2r_level(+a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat, Bool.and(Nat.is_eq(a, b), Nat.is_gt(a, 0n)), Nat.add(a, 1n), 0n)
def b2r_depth(-A: Type, a: Array<A>) -> Nat:
  match a:
    case ALeaf{v}:
      1n
    case ANode{l, r}:
      b2r_level(b2r_depth(A, l), b2r_depth(A, r))
${defs.join("")}` };
}

export interface CheckerQuestion {
  readonly ir: IrModule;
  readonly probe: IrDef;
  /** The type of the answer, as the probe writes it. */
  readonly type: string;
  /** The arguments of each row in Bend, where they have a term. */
  readonly rows: readonly (readonly (string | undefined)[])[];
  readonly answers: readonly (string | undefined)[];
  /** An answer of the driver as a term of Bend. */
  readonly read: (answer: string) => string;
  /** Have Bend check these definitions after the probe. */
  readonly check: (definitions: string) => Promise<{ readonly ok: boolean; readonly out: string }>;
}

/**
 * Bend cannot compile an open Array by itself, so there is nothing to run. Its checker still evaluates one: it accepts {==}
 * only if both sides come to the same value. Python made the answers, so the checker decides and Python does not.
 */
export async function askChecker({ ir, probe, type, rows, answers, read, check }: CheckerQuestion): Promise<Verdict> {
  const count = { agreed: 0, different: 0, stopped: 0, unrepresentable: 0, unchecked: 0 };
  let problem: string | undefined;
  const shape = fits(probe.returnType, ir);
  const claims = new Map<number, { readonly text: string; readonly as: "agreed" | "unrepresentable" }>();
  for (const [i, row] of rows.entries()) {
    const python = answers[i];
    const input = row.join(", ");
    const say = (what: string) => { problem ??= `case ${i} (${input.slice(0, 160)}): ${what}`; };
    const value = `${probe.shortName}(${input})`;
    if (python === undefined) {
      count.unchecked++;
      say("no answer from Python");
    } else if (row.some((term) => term === undefined || /\bundefined\b/.test(term))) {
      count.unchecked++;
      say("Bend's checker cannot take these inputs, and Bend cannot run it");
    } else if (refuses(python)) {
      if (shape) claims.set(i, { text: `{${shape.test.replace("$", () => value)} == False{} : Bool}`, as: "unrepresentable" });
      else {
        count.unchecked++;
        say(`Python ${python.slice(0, 120)}, and Bend's checker has no question about an answer of type ${type}`);
      }
    } else if (/^(RAISED|FAILED) /.test(python)) {
      count.different++;
      say(`Python ${python.slice(0, 160)}`);
    } else {
      claims.set(i, { text: `{${value} == ${read(python)} : ${type}}`, as: "agreed" });
    }
  }
  if (claims.size) {
    const asked = [...claims].map(([i, { text }]) => `def b2r_case${i}() -> ${text}:\n  {==}\n`);
    const { ok, out } = await check(`${shape?.source ?? ""}${asked.join("")}`);
    if (ok) for (const { as } of claims.values()) count[as]++;
    else {
      // The checker stops at the first claim that is false, and says nothing about the others.
      const at = Number(/^Location: b2r_case(\d+)$/m.exec(out)?.[1] ?? NaN);
      const known = claims.get(at);
      if (known) count.different++;
      count.unchecked += claims.size - (known ? 1 : 0);
      const told = out.trim().replace(/\s*\n\s*/g, " ").slice(0, 300) || "timeout";
      problem ??= known ? `case ${at} (${rows[at]!.join(", ").slice(0, 160)}): Python ${answers[at]!.slice(0, 120)}, Bend's checker ${told}` : `Bend's checker: ${told}`;
    }
  }
  return { rows: rows.length, ...count, ...(problem !== undefined && { problem }) };
}

/** What `summary` needs of an outcome. */
export interface PythonOutcome {
  readonly host?: true;
  readonly name: string;
  readonly excluded?: Exclusion;
  readonly python?: Compared;
  readonly problem?: string;
}

const tally = (reasons: readonly string[]): [string, number][] =>
  [...Map.groupBy(reasons, (r) => r)].map(([reason, all]): [string, number] => [reason, all.length]).sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));

/** Every exclusion and every failure by name, then the counts. It is only a pass if something was compared and nothing is missing. */
export function summary(outcomes: readonly PythonOutcome[], names: readonly string[], version: string): { readonly lines: readonly string[]; readonly passed: boolean } {
  const unknown = names.filter((name) => !outcomes.some((o) => o.name === name));
  const excluded = outcomes.flatMap((o) => (o.excluded ? [{ name: o.name, ...o.excluded }] : []));
  const kind = (k: Exclusion["kind"]) => excluded.filter((e) => e.kind === k).length;
  // A probe that failed before its first row is eligible as well: nobody has excluded it.
  const eligible = outcomes.filter((o) => !o.excluded);
  const failed = eligible.filter((o) => o.problem !== undefined);
  const compared = eligible.flatMap((o) => o.python ?? []);
  const missing = compared.flatMap((c) => c.missing ?? []);
  const sum = (k: keyof Rows) => compared.reduce((n, c) => n + c[k], 0);
  const rows = { agreed: sum("agreed"), different: sum("different"), stopped: sum("stopped"), unrepresentable: sum("unrepresentable"), unchecked: sum("unchecked") };
  if (Object.values(rows).reduce((a, b) => a + b, 0) !== sum("rows")) throw new Error("the counts of the rows do not add up");
  const unsound = eligible.find((o) => o.problem === undefined && (!o.host || !o.python || o.python.missing !== undefined || o.python.different + o.python.unchecked > 0 || o.python.agreed === 0));
  if (unsound) throw new Error(`${unsound.name} was not compared in full, and nothing says so`);
  const oracle = (k: Compared["oracle"]) => compared.filter((c) => c.oracle === k).length;
  const proofs = kind("proof only");
  const refused = kind("refused before both backends");
  const outside = kind("not callable from JavaScript");
  const counts = {
    python: version, inventory: outcomes.length, proof_only: proofs, candidates: outcomes.length - proofs, refused, accepted: outcomes.length - proofs - refused,
    not_exported: outside, eligible: eligible.length, modules: compared.length - missing.length, missing_modules: eligible.length - (compared.length - missing.length),
    by_javascript: oracle("javascript"), by_checker: oracle("checker"), by_nothing: eligible.length - oracle("javascript") - oracle("checker"),
    wasm_checked: eligible.filter(o => o.host).length,
    compared: compared.filter((c) => c.agreed + c.different > 0).length, passed: eligible.length - failed.length, failed: failed.length,
    rows: sum("rows"), ...rows, bend_stops: compared.reduce((n, c) => n + c.stops, 0),
  };
  const lines = [
    ...excluded.map(({ name, kind, reason }) => `EXCLUDED ${name}: ${kind}: ${reason}`),
    ...failed.map(({ name, problem }) => `DIFFERENT ${name}: ${problem}`),
    ...unknown.map((name) => `UNKNOWN ${name}: no probe has this name`),
    ...compared.length ? [] : ["NOTHING to compare: no probe here has an entry that JavaScript can call"],
    ...tally(excluded.map(({ kind, reason }) => `${kind}: ${reason}`)).map(([reason, n]) => `EXCLUSIONS ${n} ${reason}`),
    ...tally(missing).map(([reason, n]) => `MISSING ${n} ${reason}`),
    `DIFFERENTIAL ${Object.entries(counts).map(([k, v]) => `${k}=${v}`).join(" ")}`,
  ];
  return { lines, passed: compared.length > 0 && failed.length === 0 && unknown.length === 0 };
}
