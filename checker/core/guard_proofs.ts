// not Bend: b2r emits proof obligations for guards.bend and unreachable branches.
import { reject } from "../source.ts";
import { countProof } from "./spec_calls.ts";
import { FallbackReason, collectDefs, peelPa, quote, renderTree, splitCommas, type DefAst, type SpecFileAst, type Tree } from "./spec_common.ts";

const strings = (xs: Iterable<string>) => `[${[...xs].map(quote).join(", ")}]`;

/** The values in `Ok{T{}, v}, ..`, which has the last argument first. */
function values(args: string): string[] {
  return splitCommas(args).map((a) => /^\s*Ok\{\w+\{\}, ([\s\S]*)\}\s*$/.exec(a)![1]!).reverse();
}

function saysFalse(t: Tree): boolean {
  switch (t.k) {
    case "Nm": return t.s === "false";
    case "Pa": return saysFalse(t.t);
    case "Op": return t.o === "&&" && (saysFalse(t.x) || saysFalse(t.y));
    case "Le": return saysFalse(t.t);
    case "El": return t.arms.some((a) => saysFalse(a.body));
    case "Ap":
    case "ApNl": {
      // Mirror cond_branch for proof scheduling. Bend independently checks
      // the resulting list in file_rules_out, including both answers.
      const prefix = peelPa(t.f);
      if (prefix.k !== "Ap" && prefix.k !== "ApNl") return false;
      let head: Tree = t;
      while (head.k === "Ap" || head.k === "ApNl" || head.k === "Pa") head = head.k === "Pa" ? head.t : head.f;
      return head.k === "Nm" && head.s === "cond" && (saysFalse(t.f) || saysFalse(t.x));
    }
    default: return false;
  }
}

function treeUsesVar(t: Tree, v: string): boolean {
  switch (t.k) {
    case "Nm": return t.s === v;
    case "Pa": return treeUsesVar(t.t, v);
    case "Ap":
    case "ApNl": return treeUsesVar(t.f, v) || treeUsesVar(t.x, v);
    case "Op": return treeUsesVar(t.x, v) || treeUsesVar(t.y, v);
    case "Le": return (treeUsesVar(t.t, t.v) && treeUsesVar(t.x, v)) || (t.v !== v && treeUsesVar(t.t, v));
    case "El": return treeUsesVar(t.x, v) || t.arms.some((a) => !a.vs.includes(v) && treeUsesVar(a.body, v));
    default: return false;
  }
}

function hasDeadLet(t: Tree): boolean {
  switch (t.k) {
    case "Pa": return hasDeadLet(t.t);
    case "Ap":
    case "ApNl": return hasDeadLet(t.f) || hasDeadLet(t.x);
    case "Op": return hasDeadLet(t.x) || hasDeadLet(t.y);
    case "Le": return !treeUsesVar(t.t, t.v) || hasDeadLet(t.x) || hasDeadLet(t.t);
    case "El": return hasDeadLet(t.x) || t.arms.some((a) => hasDeadLet(a.body));
    default: return false;
  }
}

export class Guards {
  /** The guards that say false for some input, by their functions. */
  private readonly open = new Map<string, string>();
  private readonly order: string[] = [];
  private readonly proven = new Set<string>();
  /** Bend reads a file in order, and these need the `mean_*` of the guards. */
  private readonly last: string[] = [];
  private readonly defs: Map<string, DefAst>;
  private readonly deadOwner?: string;

  constructor(sf: SpecFileAst, functions: string[], private readonly predecessors: ReadonlySet<string> = new Set()) {
    const defs = collectDefs(sf);
    this.defs = new Map(defs.map((d) => [d.name, d]));
    const names = new Set(defs.map((d) => d.name));
    const seenOwners = new Set<string>();
    for (const d of defs) {
      const owner = /^(.+?)_fits(?:_here)*$/.exec(d.name)?.[1];
      if (!owner || !names.has(owner) || functions.includes(d.name)) continue;
      if (seenOwners.has(owner)) reject(`duplicate guard for ${owner}`);
      seenOwners.add(owner);
      const ownerDef = this.defs.get(owner);
      if (!this.deadOwner && !predecessors.has(owner) && ownerDef?.eqs.some((e) => hasDeadLet(e.r))) this.deadOwner = owner;
      if (!d.eqs.some((e) => saysFalse(e.r))) continue;
      this.open.set(owner, d.name);
      this.order.push(d.name);
    }
  }

  of(name: string): boolean {
    return this.open.has(name);
  }

  /** For the inputs of the original function, the guard has a value without its `false`. */
  show(name: string, binders: string, params: string[], args: string, proof: string): string {
    const same = this.goal(name, args);
    const guard = this.open.get(name)!;
    this.open.delete(name);
    this.proven.add(guard);
    const [without, value] = [this.run(guard, `no_false_eqs(d_${guard}())`, args), `Ok{Boo{}, fits_${guard}(${values(args).join(", ")})}`];
    const law = `law never_${guard}:\n${binders}  {${without} == ${value} : Val}\ndef never_${guard}(${params.join(", ")}):\n`;
    // An input that is not Data can be used once, so not for two lemmas.
    const once = [...binders.matchAll(/^ {2}for (\w+):/gm)].some(([, input]) => new RegExp(`\\b${input}\\b`).test(args));
    if (once) return `${law}${proof.replaceAll(same, () => `{${without} == ${value} : Val}`)}\n`;
    this.last.push(`${law}  trans(Val, ${without}, ${this.run(guard, `d_${guard}()`, args)}, ${value}, same_${guard}(${params.join(", ")}), mean_${guard}(${values(args).join(", ")}))\n`);
    return `law same_${guard}:\n${binders}  ${same}\ndef same_${guard}(${params.join(", ")}):\n${proof}\n`;
  }

  /** The same for each action that a program can make. The handle of the host stands for none of them. */
  showActions(name: string, code: string, actions: readonly { constructor: string; fields: readonly string[] }[]): string {
    const guard = this.open.get(name)!;
    this.open.delete(name);
    this.proven.add(guard);
    return actions.map(({ constructor, fields }) => {
      const params = fields.map((_, i) => `a${i}`);
      const action = `${constructor}{${params.join(", ")}}`;
      return `law never_${guard}_${constructor}:\n${fields.map((type, i) => `  for +a${i}: ${type}\n`).join("")}  {${this.run(guard, `no_false_eqs(d_${guard}())`, `Ok{${code}{}, ${action}}`)} == Ok{Boo{}, fits_${guard}(${action})} : Val}
def never_${guard}_${constructor}(${params.join(", ")}):\n  {==}\n`;
    }).join("\n");
  }

  private run(guard: string, eqs: string, args: string): string {
    return `run(${eqs}, ${quote(guard)}, [${args}])`;
  }

  /**
   * The same for a guard that takes the bits of its one input apart. `U32_to_word` gives
   * `enc_Word(32n, w)` for some word `w`, so it is enough to show it for each word.
   */
  showBits(name: string, unpack: string, rows: string[]): string | null {
    const guard = this.open.get(name)!;
    const eqs = this.defs.get(guard)!.eqs;
    const body = peelPa(eqs[0]!.r);
    if (eqs.length !== 1 || body.k !== "Le" || peelPa(eqs[0]!.l).k !== "Ap") return null;
    const input = (peelPa(eqs[0]!.l) as { k: "Ap"; x: Tree }).x;
    let head: Tree = peelPa(body.x);
    while (head.k === "Ap") head = peelPa(head.f);
    if (head.k !== "Nm" || head.s !== unpack || input.k !== "Nm") return null;
    const bits = (n: bigint) => Array.from({ length: 32 }, (_, i) => `WCon{${(n >> BigInt(i)) & 1n ? "True" : "False"}{}, `).join("") + "WNil{}" + "}".repeat(32);
    const pats = rows.map((r) => /^U32\{(.*)\}$/.exec(r)?.[1] ?? (/^\d+$/.test(r) ? bits(BigInt(r)) : null));
    if (pats.some((p) => p === null)) return null;
    const run = (t: string) => `eval(${t}, [Bind{${quote(body.v)}, Ok{T_Word{}, enc_Word(32n, w)}}, Bind{${quote(input.s)}, Ok{Big{}, x}}], Nil{})`;
    const tree = renderTree(body.t);
    const cases = pats.map((p) => `    case ${p}: {==}`).join("\n");
    return `law never_${guard}_bits:\n  for +x: B.Bin\n  for +w: Word(32n)\n  {${run(`no_false(${tree})`)} == ${run(tree)} : Val}\ndef never_${guard}_bits(x, w):\n  match w:\n${cases}\n` +
      this.show(name, "  for +a0: U32\n", ["a0"], "Ok{Big{}, B.u32_to_bin(a0)}", `  never_${guard}_bits(B.u32_to_bin(a0), WL.spec_u32_to_word(32n, B.u32_to_bin(a0)))`);
  }

  goal(name: string, args: string): string {
    const guard = this.open.get(name)!;
    return `{${this.run(guard, `no_false_eqs(d_${guard}())`, args)} == ${this.run(guard, `d_${guard}()`, args)} : Val}`;
  }

  proofs(scope = "spec()"): string[] {
    if (this.deadOwner) throw new FallbackReason(`unused let binding in guarded function ${this.deadOwner}`);
    const missing = [...this.open.keys()][0];
    if (missing) throw new FallbackReason(`the guard of ${missing} rules out an input`);
    const unproven = this.order.find((g) => !this.proven.has(g));
    if (unproven) reject(`guard ${unproven} was not proved unreachable`);
    return [
      ...this.last,
      ...[...this.predecessors].map(countProof),
      `def file_guards_ok() -> {guards_ok(spec(), functions(kernel()), required(kernel())) == True{} : Bool}:\n  {==}\n`,
      `def file_rules_out() -> {rules_out(${scope}, functions(kernel())) == ${strings(this.order)} : List<&2, String>}:\n  {==}\n`,
    ];
  }
}
