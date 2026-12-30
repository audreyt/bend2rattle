// not Bend: CLI tokenization and bridge to the Bend target policy.
import policy from "./policy/targets/targets.mjs";
import { existsSync, lstatSync } from "node:fs";
import { dirname, join } from "node:path";
import { defaultCrateName } from "./receipt_args.ts";
import type { AssuranceUsageKind } from "./verify_report.ts";
import { VerifyFailure } from "./verify_report_refusal.ts";

export const verifyUsage = `usage: b2r verify FILE.bend --proof antt [options]
  --laws FILE.bend           default: LAWS.bend alongside FILE.bend, if present
  --crate-name NAME          keep the generated module name expected by existing clients
  --require-core             reject any fallback during Bend read-back
  --clients DIR              check clients.json and the named external AnTT declarations
  --mutations DIR            check the expected rejections in mutations.json
  --compare native,wasm,rust[,python] compare actual outputs (Python 3.9+: B2R_PYTHON or python3)
  --compare-harness FILE.bend run scalar probes importing the verified kernel
  --cases FILE.json          default with --compare: cases.json alongside FILE.bend
  --receipt NEW.json         save the successful report in a new file (default: stdout)
  --workers N|all            maximum concurrent jobs (B2R_WORKERS)
  --checker legacy           retain the original unsplit Bend checking path
  --reuse DIR                reuse successful evidence in a trusted private directory
  --release                  always check afresh without reading or writing that cache

Run b2r setup --antt first. Provide at least one law or client declaration.
The proof concerns generated definitions. Testing cases does not prove binary equivalence.`;

function usageFailure(kind: AssuranceUsageKind, reason: string): never {
  throw new VerifyFailure({ stage: "usage", kind }, reason);
}

export function parseVerify(argv: readonly string[]) {
  const [kernel, ...rest] = argv;
  if (!kernel || kernel.startsWith("-") || !kernel.endsWith(".bend")) {
    usageFailure("invalid-kernel", "Expected a Bend kernel. Run b2r verify --help.");
  }
  const options = new Map<string, string>();
  const valued = ["--proof", "--laws", "--clients", "--mutations", "--compare", "--compare-harness", "--cases", "--receipt", "--crate-name", "--reuse"];
  for (let i = 0; i < rest.length; i++) {
    const flag = rest[i];
    const toggle = flag === "--require-core" || flag === "--release";
    if (!flag || (!toggle && !valued.includes(flag))) usageFailure("unknown-option", `Unknown verify option: ${flag}`);
    if (options.has(flag)) usageFailure("repeated-option", `Repeated verify option: ${flag}`);
    const value = toggle ? "yes" : rest[++i];
    if (!value?.trim() || value.startsWith("--")) usageFailure("missing-value", `${flag} requires a value.`);
    options.set(flag, value);
  }
  if (options.get("--proof") !== "antt") usageFailure("missing-proof", "verify requires --proof antt.");
  const compare = options.get("--compare");
  const tokens = compare?.split(",") ?? [];
  const targets = policy.targets(tokens.includes("native"), tokens.includes("wasm"),
    tokens.includes("rust"), tokens.includes("python"), tokens.length);
  if (compare && !targets) {
    usageFailure("invalid-targets", "Specify native,wasm,rust once each, optionally adding python once.");
  }
  if (!compare && options.has("--cases")) usageFailure("cases-without-comparison", "--cases requires --compare.");
  const harness = options.get("--compare-harness");
  if (harness && (!compare || !harness.endsWith(".bend"))) usageFailure("usage-error", "--compare-harness requires a .bend file and --compare.");
  const receipt = options.get("--receipt");
  if (receipt && lstatSync(receipt, { throwIfNoEntry: false })) {
    usageFailure("receipt-exists", `Refusing to overwrite ${receipt}. Choose a new --receipt path.`);
  }
  const sibling = join(dirname(kernel), "LAWS.bend");
  const laws = options.get("--laws") ?? (existsSync(sibling) ? sibling : undefined);
  const clients = options.get("--clients");
  if (!laws && !clients) usageFailure("no-properties", "No properties to check. Provide --laws or --clients.");
  const crateName = options.get("--crate-name") ?? defaultCrateName(kernel);
  if (!/^[a-z][a-z0-9_]*$/.test(crateName)) {
    usageFailure("invalid-crate-name", `Invalid --crate-name '${crateName}': expected lowercase ASCII letters, digits and '_', starting with a letter.`);
  }
  return {
    kernel, laws, receipt, clients, harness, python: targets === 4, requireCore: options.has("--require-core"),
    reuse: options.get("--reuse"), release: options.has("--release"),
    crateName,
    mutations: options.get("--mutations"),
    casesFile: compare ? options.get("--cases") ?? join(dirname(kernel), "cases.json") : undefined,
  };
}

export type VerifyOptions = ReturnType<typeof parseVerify>;
