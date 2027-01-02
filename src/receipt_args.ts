// not Bend: b2r CLI option plumbing for translation and receipts.
import { basename } from "node:path";
import { defaultLock } from "./loader.ts";

export interface CliArgs {
  readonly compilerLock: string;
  readonly compilerCache?: string;
  readonly kernel: string;
  readonly laws?: string;
  readonly proof?: string;
  readonly out: string;
  readonly crateName: string;
  readonly wire?: string;
  readonly allowUnprovedLaws: boolean;
  readonly check: boolean;
  readonly validateScalars?: boolean;
  readonly recursive?: boolean;
  readonly closures?: boolean;
  readonly dependent?: boolean;
  readonly implementation?: string;
  readonly lawsModule?: boolean;
  readonly structural?: boolean;
  readonly readBack?: boolean;
  readonly isolateReadBack?: boolean;
  readonly requireCore?: boolean;
  readonly verifySource?: boolean;
  readonly wasm?: boolean;
  readonly python?: boolean;
  readonly evm?: boolean;
  readonly evmState?: boolean;
}

const sourceFlags = ["--allow-unproved-laws", "--laws-module", "--require-core", "--wasm", "--python", "--evm", "--evm-state"];
const sourcePaths = ["--kernel", "--laws", "--proof", "--out", "--crate-name", "--wire"];
const receiptFlags = new Set([...sourceFlags, "--json"]);
const receiptPaths = new Set(sourcePaths);
const translationFlags = new Set([...sourceFlags, "--check", "--validate-scalars", "--recursive", "--closures", "--dependent", "--structural", "--read-back"]);
const translationPaths = new Set([...sourcePaths, "--compiler-lock", "--compiler-cache", "--implementation"]);

export function defaultCrateName(kernelPath: string): string {
  const stem = basename(kernelPath).replace(/\.[^.]+$/, "");
  const cleaned = stem.toLowerCase().replace(/[^a-z0-9_]+/g, "_").replace(/^_+|_+$/g, "");
  if (!cleaned) return "kernel";
  return /^[a-z]/.test(cleaned) ? cleaned : `k_${cleaned}`;
}

export function parseArgs(argv: string[], command: "translate" | "receipt"): CliArgs & { readonly json: boolean } {
  const receipt = command === "receipt";
  const switches = receipt ? receiptFlags : translationFlags;
  const options = receipt ? receiptPaths : translationPaths;
  const map = new Map<string, string>();
  const flags = new Set<string>();
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (!arg || flags.has(arg) || map.has(arg)) {
      throw new TypeError(`Option ${arg} was passed more than once. Pass each option at most once (run --help for usage).`);
    }
    if (switches.has(arg)) {
      flags.add(arg);
      continue;
    }
    if (!options.has(arg)) {
      if (!arg.startsWith("-")) {
        throw new TypeError(`Unexpected positional argument: ${arg}. Pass input with --kernel FILE.bend --out DIR (run b2r --help for usage).`);
      }
      throw new TypeError(`Unknown CLI option: ${arg}. Run b2r --help to see supported options.`);
    }
    const value = argv[++i];
    if (!value || value.startsWith("--")) {
      throw new TypeError(`Option ${arg} requires a value. Run b2r --help for usage.`);
    }
    map.set(arg, value);
  }
  const required = (k: string, placeholder: string): string => {
    const v = map.get(k);
    if (!v) throw new Error(`Missing required option: ${k} ${placeholder}. Pass --kernel FILE.bend --out DIR (or run --help for usage).`);
    return v;
  };
  if (receipt && map.has("--proof") && flags.has("--allow-unproved-laws")) {
    throw new TypeError("Choose --proof or --allow-unproved-laws, not both.");
  }
  if (flags.has("--evm") && flags.has("--evm-state")) throw new TypeError("Choose --evm or --evm-state, not both.");
  const kernel = required("--kernel", "FILE.bend");
  return {
    compilerLock: map.get("--compiler-lock") ?? defaultLock,
    compilerCache: map.get("--compiler-cache"),
    kernel,
    laws: map.get("--laws"),
    proof: map.get("--proof"),
    out: required("--out", "DIR"),
    crateName: map.get("--crate-name") ?? defaultCrateName(kernel),
    wire: map.get("--wire"),
    allowUnprovedLaws: flags.has("--allow-unproved-laws"),
    check: receipt || flags.has("--check"),
    validateScalars: flags.has("--validate-scalars"),
    recursive: flags.has("--recursive"),
    closures: flags.has("--closures"),
    dependent: flags.has("--dependent"),
    implementation: map.get("--implementation"),
    lawsModule: flags.has("--laws-module"),
    structural: receipt || flags.has("--structural"),
    readBack: receipt || flags.has("--read-back"),
    requireCore: flags.has("--require-core"),
    python: flags.has("--python"),
    evm: flags.has("--evm") || flags.has("--evm-state"),
    evmState: flags.has("--evm-state"),
    wasm: flags.has("--wasm"),
    json: flags.has("--json"),
  };
}
