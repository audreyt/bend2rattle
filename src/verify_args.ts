import { existsSync, lstatSync } from "node:fs";
import { dirname, join } from "node:path";
import { defaultCrateName } from "./receipt_args.ts";

export const verifyUsage = `usage: b2r verify FILE.bend --proof antt [options]
  --laws FILE.bend           default: LAWS.bend alongside FILE.bend, if present
  --crate-name NAME          keep the generated module name expected by existing clients
  --require-core             reject any fallback during Bend read-back
  --clients DIR              check clients.json and the named external AnTT declarations
  --mutations DIR            check the expected rejections in mutations.json
  --compare native,wasm,rust compare actual outputs on the supplied cases
  --cases FILE.json          default with --compare: cases.json alongside FILE.bend
  --receipt NEW.json         save the successful report in a new file (default: stdout)

Run b2r setup --antt first. Provide at least one law or client declaration.
The proof concerns generated definitions. Testing cases does not prove binary equivalence.`;

export function parseVerify(argv: readonly string[]) {
  const [kernel, ...rest] = argv;
  if (!kernel || kernel.startsWith("-") || !kernel.endsWith(".bend")) {
    throw new TypeError("Expected a Bend kernel. Run b2r verify --help.");
  }
  const options = new Map<string, string>();
  const valued = ["--proof", "--laws", "--clients", "--mutations", "--compare", "--cases", "--receipt", "--crate-name"];
  for (let i = 0; i < rest.length; i++) {
    const flag = rest[i];
    if (!flag || (flag !== "--require-core" && !valued.includes(flag))) throw new TypeError(`Unknown verify option: ${flag}`);
    if (options.has(flag)) throw new TypeError(`Repeated verify option: ${flag}`);
    const value = flag === "--require-core" ? "yes" : rest[++i];
    if (!value?.trim() || value.startsWith("--")) throw new TypeError(`${flag} requires a value.`);
    options.set(flag, value);
  }
  if (options.get("--proof") !== "antt") throw new TypeError("verify requires --proof antt.");
  const compare = options.get("--compare");
  if (compare && compare.split(",").sort().join() !== "native,rust,wasm") {
    throw new TypeError("Specify all three targets once: --compare native,wasm,rust.");
  }
  if (!compare && options.has("--cases")) throw new TypeError("--cases requires --compare.");
  const receipt = options.get("--receipt");
  if (receipt && lstatSync(receipt, { throwIfNoEntry: false })) {
    throw new TypeError(`Refusing to overwrite ${receipt}. Choose a new --receipt path.`);
  }
  const sibling = join(dirname(kernel), "LAWS.bend");
  const laws = options.get("--laws") ?? (existsSync(sibling) ? sibling : undefined);
  const clients = options.get("--clients");
  if (!laws && !clients) throw new TypeError("No properties to check. Provide --laws or --clients.");
  return {
    kernel, laws, receipt, clients, requireCore: options.has("--require-core"),
    crateName: options.get("--crate-name") ?? defaultCrateName(kernel),
    mutations: options.get("--mutations"),
    casesFile: compare ? options.get("--cases") ?? join(dirname(kernel), "cases.json") : undefined,
  };
}

export type VerifyOptions = ReturnType<typeof parseVerify>;
