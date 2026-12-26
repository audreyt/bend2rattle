import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler } from "../checker/book.ts";
import { roundtrip, summary, type Report } from "../checker/roundtrip.ts";
import type { runBend2Rattle } from "./cli.ts";
import { defaultLock } from "./loader.ts";

const kernelSource = `import Base

def transfer(+amount: Nat, +payer: Nat, +payee: Nat) -> Nat & Nat:
  Bool.pick(Nat & Nat, Nat.is_le(amount, payer),
    (Nat.sub(payer, amount), Nat.add(payee, amount)),
    (payer, payee))

def sum(accounts: Nat & Nat) -> Nat:
  (a, b) = accounts
  Nat.add(a, b)
`;

const law = "transfer_keeps_total";
const lawsSource = `import Base
import ./kernel.bend as K

law ${law}:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}
`;

function unexpected(step: string, report: Report): never {
  const problems = [...report.unread, ...report.outside].map(({ name, reason }) => `${name}: ${reason}`);
  throw new Error([`Demo failed: ${step}`, summary(report), ...problems].join("\n"));
}

export async function demo(translate: typeof runBend2Rattle): Promise<void> {
  const dir = mkdtempSync(join(tmpdir(), "bend2rattle-demo-"));
  try {
    const kernel = join(dir, "kernel.bend");
    const laws = join(dir, "LAWS.bend");
    const out = join(dir, "transfer");
    writeFileSync(kernel, kernelSource);
    writeFileSync(laws, lawsSource);
    await translate({
      compilerLock: defaultLock, kernel, laws, out, crateName: "transfer",
      structural: true, lawsModule: true, allowUnprovedLaws: true, check: false,
    });

    const engine = await compiler();
    const readBack = () => roundtrip(engine, kernel, out, { laws, proved: false });
    const original = await readBack();
    if (original.unread.length || original.outside.length || original.confirmed !== original.equations ||
        !original.checkedBy?.transfer || !original.checkedBy.sum || original.laws !== 1 || !original.lawsCheckedBy?.[law]) {
      unexpected("Bend did not confirm the original translation.", original);
    }

    const path = join(out, "src/laws.rt");
    const spec = readFileSync(path, "utf8");
    const equation = spec.split("\n").find((line) => line.includes("≡ (payer + payee)"))?.trim();
    if (!equation) throw new Error("Demo failed: could not find the total in the translated law.");
    const changed = equation.replace("payer + payee", "payer + payer");
    writeFileSync(path, spec.replace(equation, changed));
    const edited = await readBack();
    const [problem] = edited.unread;
    // The binders are amount, payer, payee. A parse error or a failed function check is not this mismatch.
    if (edited.outside.length || edited.confirmed !== original.confirmed || edited.equations !== original.equations ||
        edited.laws !== 0 || edited.unread.length !== 1 || problem?.name !== `law ${law}` ||
        !/expected : .*\(v1, v2\) : Nat/.test(problem.reason) || !/observed : .*\(v1, v1\) : Nat/.test(problem.reason)) {
      unexpected("Expected Bend to reject only the law that counts the payer twice.", edited);
    }

    console.log("Transfer law: moving money between two accounts should not change their combined balance.");
    console.log(`Bend read back the Rattle translation: ${original.confirmed}/${original.equations} equations and ${original.laws} law matched.`);
    console.log(`  Original: ${equation}`);
    console.log(`  Changed:  ${changed}`);
    console.log(`Bend rejected ${problem.name}: the changed total counts the payer twice and leaves out the payee.`);
    console.log("Read-back checks the translation. It does not prove the law.");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
