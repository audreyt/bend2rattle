// Re-emit expected specs/Lib.antt and law statements from Bend source files and
// build a separate kernel-checked AnTT verification module for `--kernel` / `--laws`.
import { existsSync, readFileSync } from "node:fs";
import { basename, resolve } from "node:path";
import { emitRattleCrate, toSnakeIdent } from "./emit_rattle.ts";
import { F32_SPEC_IMPORTS } from "./f32.ts";
import { extractIrModule } from "./ir.ts";
import { defaultLock, loadVerifiedBendBundle } from "./loader.ts";
import {
  extractLawSignatures,
  parseLeadingBinderNames,
  stripProofsForAnTT,
} from "./prove_strip.ts";

export interface ExpectedLawSpec {
  readonly displayName: string;
  readonly declName: string;
  readonly sigType: string;
  readonly binders: readonly string[];
  readonly hypCount: number;
}

export interface ExpectedBendSource {
  readonly specText: string;
  readonly verifyImports: readonly string[];
  readonly laws: readonly ExpectedLawSpec[];
}

export interface ProveSourceCheck {
  readonly kernel?: string;
  readonly laws?: string;
  readonly checkedSpec: boolean;
  readonly checkedLaws: boolean;
  readonly summary: string;
}

export async function reemitExpectedFromBend(opts: {
  readonly kernelPath: string;
  readonly lawsPath?: string;
  readonly crateName: string;
}): Promise<ExpectedBendSource> {
  const kernelAbs = resolve(opts.kernelPath);
  if (!existsSync(kernelAbs)) {
    throw new Error(`Source file for --kernel not found: ${opts.kernelPath}`);
  }
  const lawsAbs = opts.lawsPath ? resolve(opts.lawsPath) : undefined;
  if (lawsAbs && !existsSync(lawsAbs)) {
    throw new Error(`Source file for --laws not found: ${opts.lawsPath}`);
  }

  const safeCrate = /^[a-z][a-z0-9_]*$/.test(opts.crateName) ? opts.crateName : "verify_gen";
  const bundle = await loadVerifiedBendBundle({
    compilerLockPath: defaultLock,
    kernelPath: kernelAbs,
    lawsPath: lawsAbs,
    allowUnprovedLaws: true,
    structural: true,
    rejectUnsafe: true,
  });
  const ir = extractIrModule(bundle, { recursive: false, structural: true });
  const emitted = emitRattleCrate(bundle, ir, {
    crateName: safeCrate,
    lawsSource: lawsAbs ? readFileSync(lawsAbs, "utf8") : undefined,
  });

  const specText = emitted.files.find((f) => f.relPath === "specs/Lib.antt")!.content;
  const rawProofs = emitted.files.find((f) => f.relPath === "proofs/Lib.antt")!.content;
  const stripped = stripProofsForAnTT(rawProofs, safeCrate, "specs");
  const sigs = extractLawSignatures(stripped.text);

  const verifyImports: string[] = [];
  const seenImport = new Set<string>();
  for (const line of stripped.text.split("\n")) {
    const trimmed = line.trim();
    // Qualified IEEE names in the expected signature need their pinned
    // aliases. Take these only from the fresh emission, never the client.
    if (!trimmed.startsWith("from ") && !F32_SPEC_IMPORTS.includes(trimmed)) continue;
    if (trimmed.includes("Rattle.core.specs.Lemmas.Auto")) continue;
    if (!seenImport.has(trimmed)) {
      seenImport.add(trimmed);
      verifyImports.push(trimmed);
    }
  }

  const laws: ExpectedLawSpec[] = [];
  if (lawsAbs) {
    for (const law of ir.laws) {
      const declName = `law-${law.rustName ?? toSnakeIdent(law.shortName)}`;
      const sigType = sigs.get(declName);
      if (!sigType) {
        throw new Error(`Internal error: missing emitted signature for ${declName}`);
      }
      laws.push({
        displayName: law.shortName,
        declName,
        sigType,
        binders: parseLeadingBinderNames(sigType),
        hypCount: (law.limits?.length ?? 0) + law.hypotheses.length,
      });
    }
  }

  return { specText, verifyImports, laws };
}

function isPermutation(a: readonly string[], b: readonly string[]): boolean {
  if (a.length !== b.length) return false;
  const setA = new Set(a);
  if (setA.size !== a.length) return false;
  return b.every((x) => setA.has(x));
}

/**
 * Generate a standalone AnTT module that imports ONLY the verified `specs` and the
 * user's checked `b2r_user_laws`, and checks in AnTT's kernel that each admitted
 * `b2r_user_laws.law-*` actually proves the exact statement emitted from `LAWS.bend`.
 *
 * Allows hand-written proof bodies, helper lemmas, and reordered binders in `proofs/Lib.antt`,
 * while refusing any weakened, trivialized, extra-premise, or shadowed statement.
 */
export function buildLawVerifyModule(
  expected: ExpectedBendSource,
  admittedDecls: ReadonlySet<string>,
  userProofsStripped: string,
): string {
  const userSigs = extractLawSignatures(userProofsStripped);
  const lines: string[] = [
    "use specs as specs",
    "use user_laws as b2r_user_laws",
    ...expected.verifyImports,
    "",
  ];

  for (const law of expected.laws) {
    if (!admittedDecls.has(law.declName)) continue;
    const usedNames = new Set(law.binders);
    const hypNames: string[] = [];
    for (let i = 0; i < law.hypCount; i++) {
      let cand = `b2r_h${i}`;
      while (usedNames.has(cand)) cand = `${cand}_`;
      usedNames.add(cand);
      hypNames.push(cand);
    }

    const userSig = userSigs.get(law.declName);
    const userBinders = userSig ? parseLeadingBinderNames(userSig) : [];
    const callBinders = isPermutation(userBinders, law.binders) ? userBinders : law.binders;

    const lhsArgs = [...law.binders, ...hypNames];
    const rhsArgs = [...callBinders, ...hypNames];
    const lhs = ["verify-" + law.declName, ...lhsArgs].join(" ");
    const rhs = [`b2r_user_laws.${law.declName}`, ...rhsArgs].join(" ");
    lines.push(`pub verify-${law.declName} : ${law.sigType}`);
    lines.push(`${lhs} = ${rhs}`);
    lines.push("");
  }

  return `${lines.join("\n").trimEnd()}\n`;
}

export function describeSourceCheck(opts: {
  readonly dir: string;
  readonly kernel?: string;
  readonly laws?: string;
  readonly hasLaws: boolean;
  readonly specMatched: boolean;
  readonly checkedLaws?: boolean;
}): ProveSourceCheck {
  const kName = opts.kernel ? basename(opts.kernel) : undefined;
  const lName = opts.laws ? basename(opts.laws) : undefined;
  if (kName && !opts.specMatched) {
    return {
      kernel: opts.kernel,
      laws: opts.laws,
      checkedSpec: false,
      checkedLaws: false,
      summary: `could not confirm specs/Lib.antt against ${kName}; law statements were not checked.`,
    };
  }
  if (kName && lName) {
    return {
      kernel: opts.kernel,
      laws: opts.laws,
      checkedSpec: opts.specMatched,
      checkedLaws: Boolean(opts.checkedLaws),
      summary: opts.checkedLaws
        ? `compared specs/Lib.antt and law statements against ${kName} and ${lName} as written by bend2rattle.`
        : `compared specs/Lib.antt against ${kName}; could not check all law statements against ${lName}.`,
    };
  }
  if (kName) {
    return {
      kernel: opts.kernel,
      checkedSpec: opts.specMatched,
      checkedLaws: false,
      summary: opts.hasLaws
        ? `compared specs/Lib.antt against ${kName} as written by bend2rattle; law statements in proofs/Lib.antt were NOT compared against any Bend laws file (pass --laws FILE.bend to check them).`
        : `compared specs/Lib.antt against ${kName} as written by bend2rattle.`,
    };
  }
  return {
    checkedSpec: false,
    checkedLaws: false,
    summary: opts.hasLaws
      ? `checked specs/Lib.antt and proofs/Lib.antt as written in ${opts.dir}; specs/Lib.antt and law statements were NOT compared against any Bend source file (pass --kernel and --laws to check them).`
      : `checked specs/Lib.antt as written in ${opts.dir}; it was NOT compared against any Bend source file (pass --kernel to check it).`,
  };
}
