// not Bend: b2r's untrusted proof generator. Bend checks the shared law
// and each application, including every bit-difference witness.
export type CharMiss = {
  readonly code: string;
  readonly comparison: string;
  readonly witness: string;
};

type Row = {
  readonly law: string;
  readonly body: string;
  readonly binders: readonly { readonly name: string; readonly type: string; readonly erased: boolean }[];
};

type Branch = {
  readonly run: string;
  readonly result: string;
  readonly proof: string;
  readonly misses: readonly CharMiss[];
};

// A default branch has the same meaning for every character unequal to
// all its keys. Prove it once with those inequalities as hypotheses. The
// conclusion uses the *branch result*, not the original function applied
// to an unknown character: only the concrete bit pattern reduces that call.
export class CaseHelpers {
  readonly definitions: string[] = [];
  private readonly shared = new Map<string, string>();

  charDefault(row: Row, branch: Branch): string | undefined {
    const { run, result, proof, misses } = branch;
    const code = misses[0]?.code;
    if (!code || misses.some(m => m.code !== code) || row.body !== "{==}") return;
    const fields = row.binders.filter(b => b.type === "String" || b.type === "Bool");
    const words = row.binders.filter(b => /^Word\(\d+n\)$/.test(b.type));
    const tail = words[0]?.name;
    if (!tail || words.length !== 1 || fields.length + 1 !== row.binders.length ||
        row.binders.some(b => b.erased || b.name.startsWith("b2r_miss_"))) return;

    const params = fields.map(b => `+${b.name}: ${b.type}`);
    const names = fields.map(b => b.name);
    const args = [...names, code];
    params.push("+b2r_miss_code: U32");
    names.push("b2r_miss_code");
    let body = proof;
    for (const [i, miss] of misses.entries()) {
      const name = `b2r_miss_${i}`;
      params.push(`${name}: {${miss.comparison} == False{} : Bool}`);
      names.push(name);
      args.push(miss.witness);
      body = body.replace(miss.witness, name);
    }
    const general = (s: string) => s.replaceAll(code, "b2r_miss_code");
    const claim = general(`  for ${params.join("\n  for ")}\n  {${run} == ${result} : Val}`);
    const term = general(body);
    // Other uses of the tail require its original specialized proof.
    if (new RegExp(`\\b${tail}\\b`).test(claim + "\n" + term)) return;
    const key = `${claim}\n${term}`;
    let helper = this.shared.get(key);
    if (!helper) {
      helper = `miss_${row.law}`;
      this.shared.set(key, helper);
      this.definitions.push(`law ${helper}:\n${claim}\ndef ${helper}(${names.join(", ")}):\n  ${term}\n`);
    }
    return `${helper}(${args.join(", ")})`;
  }
}
