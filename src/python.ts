// not Bend: b2r's TypeScript backend prints the checked structural IR as Python 3.9.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { sha256Hex } from "./loader.ts";
import { cpuForks } from "./cpu_fork.ts";
import { pythonBatch } from "./python_batch.ts";
import type { batchRows } from "./wasm_batch.ts";
import { usesF32 } from "./f32.ts";
import { prune } from "./gpu_terms.ts";
import type { IrDef, IrExpr, IrModule, IrPattern, IrPrimitiveOp, IrType } from "./ir.ts";
import { mentions } from "./preconditions.ts";
import { PROGRAM, PythonTypes, type Obstacle } from "./python_adt.ts";
import { pythonF32Primitive, pythonF32Runtime } from "./python_f32.ts";
import { NESTING, planCalls, type PythonCall } from "./python_runtime_calls.ts";
import { pythonCells, RULED_OUT, type PythonCells } from "./python_runtime_cells.ts";
import { pythonRuntime } from "./python_runtime.ts";
import { Bend2RattleUnsupportedError } from "./unsupported.ts";

export const pythonPath = "python/kernel.py";
export const pythonCommand = () => process.env.B2R_PYTHON ?? "python3";

// Names from the source are only ever string keys. Generated identifiers live
// in a private namespace, including the builtins used by the runtime checks.
function unsupported(name: string, feature: string): never {
  throw new Bend2RattleUnsupportedError(`Python 3.9 (${name})`, feature);
}

// Operands have already been evaluated, including both arms of strict pick.
function primitive(name: string, op: IrPrimitiveOp, args: readonly string[]): string {
  const [x, y, z] = args;
  switch (op) {
    case "Bool.and": return `${x} and ${y}`;
    case "Bool.or": return `${x} or ${y}`;
    case "Bool.not": return `not ${x}`;
    case "Bool.pick": return `${y} if ${x} else ${z}`;
    case "Nat.is_eq": case "U32.is_eq": case "String.eq": return `${x} == ${y}`;
    case "Nat.is_lt": case "U32.is_lt": return `${x} < ${y}`;
    case "Nat.is_le": case "U32.is_le": return `${x} <= ${y}`;
    case "Nat.is_gt": case "U32.is_gt": return `${x} > ${y}`;
    case "Nat.is_ge": case "U32.is_ge": return `${x} >= ${y}`;
    case "Nat.max": return `_b.max(${x}, ${y})`;
    case "Nat.min": return `_b.min(${x}, ${y})`;
    case "Nat.add": return `_nat(${x} + ${y})`;
    case "Nat.sub": return `_b.max(0, ${x} - ${y})`;
    case "Nat.mul": return `_nat(${x} * ${y})`;
    case "Nat.div": return `${x} // ${y}`;
    case "Nat.mod": return `${x} % ${y}`;
    case "Nat.show": return `_b.str(${x})`;
    case "U32.add": return `(${x} + ${y}) & 0xffffffff`;
    case "U32.sub": return `(${x} - ${y}) & 0xffffffff`;
    case "U32.mul": return `(${x} * ${y}) & 0xffffffff`;
    case "U32.div": return `${x} // ${y} if ${y} else 0`;
    case "U32.mod": return `${x} % ${y} if ${y} else ${x}`;
    case "U32.and": return `${x} & ${y}`;
    case "U32.or": return `${x} | ${y}`;
    case "U32.xor": return `${x} ^ ${y}`;
    case "U32.not": return `${x} ^ 0xffffffff`;
    case "U32.inc": return `(${x} + 1) & 0xffffffff`;
    case "U32.shl": return `(${x} << 1) & 0xffffffff`;
    case "U32.shr": return `${x} >> 1`;
    case "U32.shln": return `(${x} << ${y}) & 0xffffffff if ${y} < 32 else 0`;
    case "U32.shrn": return `${x} >> ${y} if ${y} < 32 else 0`;
    case "U32.to_nat": return `${x}`;
    case "U32.from_nat": return `${x} & 0xffffffff`;
    case "String.append": return `${x} + ${y}`;
    case "String.starts_with": return `${x}.startswith(${y})`;
    case "String.is_empty": return `not ${x}`;
    default: return pythonF32Primitive(op, args) ?? unsupported(name, op);
  }
}

/** A block of statements. An expression that its text has already computed has a name. */
class Block {
  private readonly known = new Map<string, string>();
  constructor(readonly depth: number, private readonly outer?: Block) {}
  inner(): Block { return new Block(this.depth + 1, this); }
  find(text: string): string | undefined { return this.known.get(text) ?? this.outer?.find(text); }
  name(text: string, name: string) { this.known.set(text, name); }
}

type Scope = ReadonlyMap<string, string>;
type Match = Extract<IrExpr, { kind: "Match" }>;

/** Literals, and tuples of nothing else, which Python makes once. Any other operand is a name. */
const literal = (atom: string) => /^[\d(TF'"]/.test(atom);
const depth = (atom: string) => /^\(*/.exec(atom)![0].length;

/** What the definitions of one module share while they are printed. */
class Module {
  readonly types: PythonTypes;
  readonly calls: ReadonlyMap<string, PythonCall>;
  readonly ids: ReadonlyMap<string, string>;
  readonly cells: PythonCells | undefined;
  /** Functions for the parts of a body that Python would find too deep. */
  readonly parts: string[] = [];
  private readonly constants = new Map<string, string>();

  constructor(readonly ir: IrModule) {
    this.types = new PythonTypes(ir);
    this.cells = pythonCells(ir);
    this.calls = planCalls(ir, this.cells?.bodies);
    this.ids = new Map(ir.defs.map((d, i) => [d.shortName, `_f${i}`]));
  }

  constant(text: string): string {
    const known = this.constants.get(text);
    if (known) return known;
    const name = `_c${this.constants.size}`;
    this.constants.set(text, name);
    return name;
  }

  get constantLines(): string | undefined {
    return this.constants.size ? [...this.constants].map(([text, name]) => `${name} = ${text}`).join("\n") : undefined;
  }

  /** The characters of a String that is there in full. */
  characters(e: IrExpr): string | undefined {
    const text = this.types.text;
    if (!text) return;
    let chars = "";
    for (let at = e; at.kind === "Ctor"; at = at.args[1]!) {
      const adt = this.types.adt(at.adt);
      if (adt.fullName !== "String") return;
      if (this.types.number(adt, at.ctor, at.args.length) === text.nil) return chars;
      const [head] = at.args;
      // Keep non-scalars in the tuple chain until the output boundary.
      if (head?.kind !== "U32Lit" || head.value > 0x10ffff || (head.value >= 0xd800 && head.value <= 0xdfff)) return;
      chars += String.fromCodePoint(head.value);
    }
  }
}

/** Prints one function. `store` names the variable for an answer; without it the answer is returned. */
class Body {
  readonly lines: string[] = [];
  private serial = 0;
  private parts = 0;
  private yields = false;

  constructor(private readonly module: Module, private readonly def: IrDef, private readonly id: string,
    private readonly suspends: boolean, private readonly loop: readonly string[] | undefined) {}

  private refuse(feature: string): never { return unsupported(this.def.shortName, feature); }
  private line(block: Block, text: string) { this.lines.push(`${"    ".repeat(block.depth)}${text}`); }
  private fresh() { return `v${this.serial++}`; }

  function(params: readonly string[], e: IrExpr, scope: Scope): string {
    if (this.loop) this.line(new Block(1), "while True:");
    this.give(e, scope, new Block(this.loop ? 2 : 1));
    // Without a yield it would run at once, on the stack of its caller.
    if (this.suspends && !this.yields) this.line(new Block(1), "yield");
    return [`def ${this.id}(${params.join(", ")}):`, ...this.lines].join("\n");
  }

  // Linearize to temporaries, not nested ternaries. This keeps a shared value
  // single-use in the printer and evaluates only the chosen non-strict arm.
  // Every value is immutable and every call pure, so equal text has an equal value.
  private store(block: Block, text: string): string {
    const known = block.find(text);
    if (known) return known;
    const name = this.fresh();
    this.line(block, `${name} = ${text}`);
    block.name(text, name);
    return name;
  }

  private call(id: string, args: readonly string[], suspends: boolean): string {
    const text = `${id}(${args.join(", ")})`;
    if (!suspends) return text;
    if (!this.suspends) return `_run(${text})`;
    this.yields = true;
    return `yield ${text}`;
  }

  private callee(e: Extract<IrExpr, { kind: "Call" }>) {
    const id = this.module.ids.get(e.fn) ?? this.refuse(`unknown callee ${e.fn}`);
    return { id, suspends: this.module.calls.get(e.fn)!.suspends };
  }

  /** The value of an expression, as a literal or a name. */
  private atom(e: IrExpr, scope: Scope, block: Block): string {
    const visit = (arg: IrExpr) => this.atom(arg, scope, block);
    switch (e.kind) {
      case "Var": return scope.get(e.name) ?? this.refuse(`unbound ${e.name}`);
      case "NatLit":
        if (e.value < 0n || e.value >= (1n << 48n)) return this.refuse("Nat literal outside the native range");
        return String(e.value);
      case "U32Lit": return String(e.value);
      case "BoolLit": return e.value ? "True" : "False";
      case "F32Lit": return this.module.constant(`_f32_from_bits(${e.bits})`);
      case "StrLit": return JSON.stringify(e.value);
      case "Ctor": {
        const adt = this.module.types.adt(e.adt);
        if (adt.empty) return this.refuse(`a value of the empty type ${adt.shortName}`);
        if (e.adt === this.module.cells?.adt) return "()";
        const chars = this.module.characters(e);
        if (chars) return this.module.constant(`_text(${JSON.stringify(chars)})`);
        const args = e.args.map(visit);
        const text = `(${[this.module.types.number(adt, e.ctor, args.length), ...args].join(", ")}${args.length ? "" : ","})`;
        // Python's parser has a limit for parentheses too.
        return args.every((a) => literal(a) && depth(a) < 16) && text.length < 120 ? text : this.store(block, text);
      }
      case "Prim": return this.store(block, primitive(this.def.shortName, e.op, e.args.map(visit)));
      case "Call": {
        const { id, suspends } = this.callee(e);
        return this.store(block, this.call(id, e.args.map(visit), suspends));
      }
      case "Let": return this.atom(e.body, this.bind(e, scope, block), block);
      case "If":
        if (e.strict) {
          const [cond, yes, no] = [e.cond, e.thenBranch, e.elseBranch].map(visit);
          return this.store(block, `${yes} if ${cond} else ${no}`);
        }
        break;
      case "Match": case "Impossible": break;
      default: return this.refuse(e.kind);
    }
    const name = this.fresh();
    this.give(e, scope, block, name);
    return name;
  }

  private bind(e: Extract<IrExpr, { kind: "Let" }>, scope: Scope, block: Block): Scope {
    const local = new Map(scope);
    for (const b of e.bindings) local.set(b.name, this.atom(b.value, e.parallel ? scope : local, block));
    return local;
  }

  /** Return the value of an expression, or store it. Only here do statements nest. */
  private give(e: IrExpr, scope: Scope, block: Block, store?: string): void {
    const branches = e.kind === "Match" ? e.arms.length : e.kind === "If" && !e.strict ? 1 : 0;
    // Where arms return, the next one needs no `elif`, and Python has a limit for those as well.
    if (branches && (block.depth >= NESTING || (store && branches > NESTING))) return this.apart(e, scope, block, store);
    switch (e.kind) {
      case "Let": return this.give(e.body, this.bind(e, scope, block), block, store);
      case "Impossible": return this.line(block, RULED_OUT);
      case "Match": return this.match(e, scope, block, store);
      case "If": {
        if (e.strict) break;
        this.line(block, `if ${this.atom(e.cond, scope, block)}:`);
        this.give(e.thenBranch, scope, block.inner(), store);
        if (!store) return this.give(e.elseBranch, scope, block);
        this.line(block, "else:");
        return this.give(e.elseBranch, scope, block.inner(), store);
      }
      case "Call": {
        if (store) break;
        const { id, suspends } = this.callee(e);
        const args = e.args.map((a) => this.atom(a, scope, block));
        if (this.loop && e.fn === this.def.shortName) {
          const changed = this.loop.flatMap((p, i) => (p === args[i] ? [] : [[p, args[i]!]]));
          if (changed.length) this.line(block, `${changed.map(([p]) => p).join(", ")} = ${changed.map(([, a]) => a).join(", ")}`);
          return this.line(block, "continue");
        }
        // _run puts a returned generator in the place of this one.
        return this.line(block, `return ${suspends && this.suspends ? `${id}(${args.join(", ")})` : this.call(id, args, suspends)}`);
      }
    }
    const value = this.atom(e, scope, block);
    this.line(block, store ? `${store} = ${value}` : `return ${value}`);
  }

  private match(e: Match, scope: Scope, block: Block, store: string | undefined): void {
    const value = this.atom(e.scrutinee, scope, block);
    const seen = new Set<string>();
    for (const [i, { pattern, body }] of e.arms.entries()) {
      const { test, key, all, fields } = this.pattern(pattern, value);
      seen.add(key);
      const last = pattern.kind === "Wildcard" || seen.size === all;
      const nested = !last || Boolean(store && i);
      if (nested) this.line(block, last ? "else:" : `${store && i ? "elif" : "if"} ${test}:`);
      const inner = nested ? block.inner() : block;
      const local = new Map(scope);
      for (const [name, text] of fields) {
        if (text === value) local.set(name, value);
        // Leave out what the arm does not use. If it does all the same, the name is unbound.
        else if (mentions(body, (x) => x.kind === "Var" && x.name === name)) local.set(name, this.store(inner, text));
        else local.delete(name);
      }
      this.give(body, local, inner, store);
      if (last) return;
    }
    if (store && e.arms.length) this.line(block, "else:");
    this.line(store && e.arms.length ? block.inner() : block, "raise _b.ValueError('unmatched pattern')");
  }

  /** `all` is how many different keys leave nothing to match. */
  private pattern(p: IrPattern, value: string): { test: string; key: string; all: number; fields: (readonly [string, string])[] } {
    switch (p.kind) {
      case "Ctor": {
        const adt = this.module.types.adt(p.adt);
        const n = this.module.types.number(adt, p.ctor, p.binds.length);
        return { test: `${value}[0] == ${n}`, key: `${n}`, all: adt.ctors.length, fields: p.binds.map((b, i) => [b, `${value}[${i + 1}]`]) };
      }
      case "Bool": return { test: p.value ? value : `not ${value}`, key: `${p.value}`, all: 2, fields: [] };
      case "NatZero": return { test: `${value} == 0`, key: "zero", all: 2, fields: [] };
      case "NatSucc": return { test: `${value} > 0`, key: "more", all: 2, fields: [[p.bind, `${value} - 1`]] };
      case "Wildcard": return { test: "True", key: "", all: 1, fields: p.bind === undefined ? [] : [[p.bind, value]] };
      default: return this.refuse(`pattern ${p.kind}`);
    }
  }

  /** Print an expression as a function of its own, and call that. */
  private apart(e: IrExpr, scope: Scope, block: Block, store: string | undefined): void {
    const names = new Map<string, string>();
    const local = new Map<string, string>();
    mentions(e, (x) => {
      const value = x.kind === "Var" ? scope.get(x.name) : undefined;
      if (x.kind !== "Var" || value === undefined) return false;
      if (!literal(value) && !names.has(value)) names.set(value, `q${names.size}`);
      local.set(x.name, names.get(value) ?? value);
      return false;
    });
    const id = `${this.id}_${this.parts++}`;
    this.module.parts.push(new Body(this.module, this.def, id, this.suspends, undefined).function([...names.values()], e, local));
    const args = [...names.keys()];
    this.line(block, store ? `${store} = ${this.call(id, args, this.suspends)}` : `return ${id}(${args.join(", ")})`);
  }
}

function definition(module: Module, def: IrDef): string {
  const { loops, suspends } = module.calls.get(def.shortName)!;
  const params = def.params.map((_, i) => `p${i}`);
  const cells = module.cells?.bodies.get(def.shortName);
  if (cells) return [`def ${module.ids.get(def.shortName)}(${params.join(", ")}):`, ...cells.map((line) => `    ${line}`)].join("\n");
  const scope = new Map(def.params.map((p, i) => [p.rustName, `p${i}`]));
  return new Body(module, def, module.ids.get(def.shortName)!, suspends, loops ? params : undefined).function(params, def.body, scope);
}

/** The function that Python calls: it checks and reads the arguments, and writes the answer. */
function entry(module: Module, def: IrDef, id: string): string {
  const { types } = module;
  const cross = (value: string, type: IrType, how: "_read" | "_write") => {
    const kind = types.kind(type);
    return typeof kind === "string" ? `_check(${value}, '${kind}'${how === "_write" ? ", output=True" : ""})` : `${how}(${value}, ${kind})`;
  };
  const params = def.params.map((_, i) => `p${i}`);
  const inner = `${module.ids.get(def.shortName)}(${params.join(", ")})`;
  return [
    `def ${id}(${params.join(", ")}):`,
    ...def.params.map((p, i) => `    p${i} = ${cross(`p${i}`, p.type, "_read")}`),
    `    return ${cross(module.calls.get(def.shortName)!.suspends ? `_run(${inner})` : inner, def.returnType, "_write")}`,
  ].join("\n");
}

const sameType = (a: IrType, b: IrType) => JSON.stringify(a) === JSON.stringify(b);

/** Why Python cannot call a definition, if it cannot. */
function hidden(module: Module, def: IrDef): Obstacle | undefined {
  if (def.typeParams?.length) return { reason: "it is generic" };
  const { shared } = module.ir;
  if (shared) {
    // Shared arrays become numbers of cells inside. Only what kept its types can be called.
    const source = shared.defByName.get(def.shortName);
    if (!source || source.params.length !== def.params.length || !sameType(source.returnType, def.returnType) ||
      !source.params.every((p, i) => sameType(p.type, def.params[i]!.type))) return { reason: "it works on the cells of shared arrays" };
  }
  const found = [...def.params.map((p) => p.type), def.returnType].flatMap((t) => module.types.obstacles(t));
  return found.find((o) => o.host) ?? found[0];
}

const table = (name: string, rows: readonly string[]) => `${name} = {\n${rows.map((r) => `    ${r},`).join("\n")}\n}`;

export function pythonModule(source: IrModule, publicRows: ReturnType<typeof batchRows> = []): string {
  if (source.programs?.length) return unsupported("module", PROGRAM.reason);
  // An unused, non-strict let does not run. Prune before planning the call
  // graph as well as printing, so a dead call cannot force an overflow.
  const defs = source.defs.map(d => ({ ...d, body: prune(d.body) }));
  const ir = { ...source, defs, defByName: new Map(defs.map(d => [d.shortName, d])) };
  const module = new Module(ir);
  const exposed: IrDef[] = [];
  const left: { readonly name: string; readonly reason: string }[] = [];
  for (const def of ir.defs) {
    if (def.literal !== undefined) continue;
    const obstacle = hidden(module, def);
    // A caller would take a module without it for the entire program.
    if (obstacle?.host) return unsupported(def.shortName, obstacle.reason);
    if (obstacle) left.push({ name: def.shortName, reason: obstacle.reason });
    else exposed.push(def);
  }
  if (!exposed.length) return unsupported(left[0]?.name ?? "module", left[0]?.reason ?? "no runtime definitions");
  const functions = ir.defs.map((d) => definition(module, d));
  const entries = exposed.map((d, i) => entry(module, d, `_e${i}`));
  // No public batch metadata without a verified source ABI. Python may
  // expose additional helpers as scalar calls; do not schedule those.
  const visible = new Set(exposed.map(d => d.shortName));
  const rows = publicRows.filter(row => visible.has(row.name));
  const cpu = rows.length ? [
    readFileSync(join(import.meta.dir, "policy/cpu/policy.py"), "utf8").trimEnd(),
    pythonForks(rows, source),
    pythonBatch(rows.map(r => r.name)),
  ] : [];
  const { types } = module;
  const text = [
    ...pythonRuntime({
      f32: usesF32(ir) ? pythonF32Runtime : undefined, text: types.text, data: types.table !== undefined,
      suspends: [...module.calls.values()].some((c) => c.suspends),
    }),
    ...(types.table ? [types.table] : []),
    ...(module.constantLines ? [module.constantLines] : []),
    ...functions, ...module.parts, ...entries,
    table("FUNCTIONS", exposed.map((d, i) => `${JSON.stringify(d.shortName)}: _e${i}`)),
    // Nothing is left out without a word.
    ...(left.length ? [`# What Python cannot call, and why.\n${table("UNAVAILABLE",
      left.map(({ name, reason }) => `${JSON.stringify(name)}: ${JSON.stringify(reason)}`))}`] : []),
    ...cpu,
    `for _name, _function in FUNCTIONS.items():
    if (_name.isascii() and _name.isidentifier() and not _name.startswith('_')
            and not _keyword.iskeyword(_name) and _name not in _b.globals()):
        _b.globals()[_name] = _function
`].join("\n\n\n");
  // A parent can itself have imported timestamp-valid but obsolete bytecode.
  // Tag each generated build so it cannot mix results with a newer worker.
  return rows.length ? `${text}\n_POOL_BUILD = "${sha256Hex(text)}"\n` : text;
}

/** Build time only: the scheduling policy shares the normal printer, not the
 * public function table, aliases or private function names of a user kernel. */
export function pythonCpuPolicy(ir: IrModule): string {
  const module = new Module(ir);
  const lines = ir.defs.map((def) => definition(module, def));
  const exports = ["lanes", "cut", "auto_workers", "default_grain"].map((name) => {
    const id = module.ids.get(name);
    if (!id) throw new Error(`Missing CPU policy definition: ${name}`);
    return id;
  });
  if (module.cells || module.constantLines || module.parts.length || [...module.calls.values()].some((c) => c.suspends)) {
    throw new Error("CPU policy requires more than the common Python scalar runtime");
  }
  const body = [...lines, `return ${exports.join(", ")}`].join("\n\n").replace(/^(?=.)/gm, "    ");
  return `# Generated by scripts/build-policy.ts from src/policy/cpu/kernel.bend.\ndef _cpu_policy():\n${body}\n\n\n_cpu_lanes, _cpu_cut, _cpu_workers, _cpu_grain = _cpu_policy()\n`;
}

/** Both hosts use the same checked plan; Python entries check types before
 * serializing a single argument and again in the child as on a scalar call. */
function pythonForks(rows: ReturnType<typeof batchRows>, source: IrModule): string {
  const plans = cpuForks(source, rows.map(({ name }) => name));
  const kinds = new Map(rows.map(({ name, params }) => [name, params]));
  const descriptors = plans.map(plan => ({ ...plan, params: kinds.get(plan.name) }));
  return `_cpu_plans = {p['name']: p for p in ${JSON.stringify(descriptors)}}
FORKS = _b.tuple(_cpu_plans)


def _cpu_call(pool, name):
    plan = _cpu_plans.get(name)

    def call(*args):
        pool._ready()
        if plan is None:
            return FUNCTIONS[name](*args)
        kinds = plan['params']
        if _b.len(args) != _b.len(kinds):
            raise _b.TypeError(name + ' expects ' + _b.str(_b.len(kinds)) + ' arguments')
        for arg, kind in _b.zip(args, kinds):
            _check(arg, kind)
        tasks = [(branch['name'], _b.tuple(args[i] for i in branch['args']))
                 for branch in plan['branches']]
        slots = args + _b.tuple(pool._fork(tasks))
        join = plan['join']
        return FUNCTIONS[join['name']](*(slots[i] for i in join['args']))

    return call`;
}
