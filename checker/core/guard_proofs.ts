// Asks guards.bend about every `_fits` guard, and shows where a guard that says false is out of reach.
import { FallbackReason, collectDefs, peelPa, quote, renderTree, type DefAst, type SpecFileAst, type Tree } from "./spec_common.ts";

const strings = (xs: Iterable<string>) => `[${[...xs].map(quote).join(", ")}]`;

function saysFalse(t: Tree, host: string): boolean {
  switch (t.k) {
    case "Nm": return t.s === "false";
    case "Pa": return saysFalse(t.t, host);
    case "Op": return t.o === "&&" && (saysFalse(t.x, host) || saysFalse(t.y, host));
    case "Le": return saysFalse(t.t, host);
    case "El": return t.arms.some((a) => a.c !== host && saysFalse(a.body, host));
    case "Ap":
    case "ApNl": {
      let head: Tree = t;
      while (head.k === "Ap" || head.k === "ApNl" || head.k === "Pa") head = head.k === "Pa" ? head.t : head.f;
      return head.k === "Nm" && head.s === "cond" && (saysFalse(t.f, host) || saysFalse(t.x, host));
    }
    default: return false;
  }
}

export class Guards {
  /** The guards that say false for some input, by their functions. */
  private readonly open = new Map<string, { guard: string; host: string }>();
  private readonly order: string[] = [];
  private readonly defs: Map<string, DefAst>;

  constructor(sf: SpecFileAst, private readonly functions: string[], private readonly required: string[]) {
    const defs = collectDefs(sf);
    this.defs = new Map(defs.map((d) => [d.name, d]));
    const names = new Set(defs.map((d) => d.name));
    for (const d of defs) {
      const owner = /^(.+?)_fits(?:_here)*$/.exec(d.name)?.[1];
      if (!owner || !names.has(owner) || functions.includes(d.name)) continue;
      const host = owner.startsWith("start_") ? `${d.sig[0]}Handle` : "";
      if (!d.eqs.some((e) => saysFalse(e.r, host))) continue;
      this.open.set(owner, { guard: d.name, host });
      this.order.push(d.name);
    }
  }

  of(name: string): boolean {
    return this.open.has(name);
  }

  /** For the inputs of the original function, the guard says the same if \`false\` has no value. */
  show(name: string, binders: string, params: string[], args: string, proof: string): string {
    const { guard, host } = this.open.get(name)!;
    this.open.delete(name);
    const run = (eqs: string) => `run(${eqs}, ${quote(guard)}, [${args}])`;
    return `law never_${guard}:\n${binders}  {${run(`no_false_eqs(d_${guard}(), ${quote(host)})`)} == ${run(`d_${guard}()`)} : Val}\ndef never_${guard}(${params.join(", ")}):\n${proof}\n`;
  }

  /**
   * The same for a guard that takes the bits of its one input apart. `U32_to_word` gives
   * `enc_Word(32n, w)` for some word `w`, so it is enough to show it for each word.
   */
  showBits(name: string, unpack: string, rows: string[]): string | null {
    const { guard, host } = this.open.get(name)!;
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
    return `law never_${guard}_bits:\n  for +x: B.Bin\n  for +w: Word(32n)\n  {${run(`no_false(${tree}, ${quote(host)})`)} == ${run(tree)} : Val}\ndef never_${guard}_bits(x, w):\n  match w:\n${cases}\n` +
      this.show(name, "  for +a0: U32\n", ["a0"], "Ok{Big{}, B.u32_to_bin(a0)}", `  never_${guard}_bits(B.u32_to_bin(a0), WL.spec_u32_to_word(32n, B.u32_to_bin(a0)))`);
  }

  goal(name: string, args: string): string {
    const { guard, host } = this.open.get(name)!;
    return `{run(no_false_eqs(d_${guard}(), ${quote(host)}), ${quote(guard)}, [${args}]) == run(d_${guard}(), ${quote(guard)}, [${args}]) : Val}`;
  }

  proofs(): string[] {
    const missing = [...this.open.keys()][0];
    if (missing) throw new FallbackReason(`the guard of ${missing} rules out an input`);
    const functions = strings(this.functions);
    return [
      `def file_guards_ok() -> {guards_ok(spec(), ${functions}, ${strings(new Set(this.required))}) == True{} : Bool}:\n  {==}\n`,
      `def file_rules_out() -> {rules_out(spec(), ${functions}) == ${strings(this.order)} : List<&2, String>}:\n  {==}\n`,
    ];
  }
}
