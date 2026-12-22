#!/usr/bin/env bun
import { createHash } from "node:crypto";
import { lstatSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { reconstruct } from "./certificate.ts";
import { inventory, reject, type Bend, type Book } from "./source.ts";

// Bend 2.0.41, revision 4196f030447ad669a56a6fefa061203d8d0c1d5b.
// The cache key is only a locator. Never import code from the output or
// select the executable using a lock provided by the certificate producer.
export const cacheKey = "f9980ebf605852713f254bcccb91d940c60353cbcf688b428688f6acce98199c";
export const pins = {
  "bend.ts": "24e424ae6a540bd8930a26b8e87a270d2be7c16835a3dbf85adc43348b0ce6e6",
  "base.bend": "bf00428ba6320fc92de5db11d2c2efd59ebbea8716b0ff8406b19e6f0a97676a",
} as const;

export function sha256(bytes: Buffer | string): string {
  return createHash("sha256").update(bytes).digest("hex");
}

export function file(path: string): Buffer {
  if (!lstatSync(path).isFile()) reject(`expected a regular file: ${path}`);
  return readFileSync(path);
}

function utf8(bytes: Buffer): string {
  const text = bytes.toString("utf8");
  if (!Buffer.from(text).equals(bytes)) reject("invalid UTF-8");
  return text;
}

async function pinned(cache: string, dir: string): Promise<Bend> {
  for (const [name, digest] of Object.entries(pins)) {
    const bytes = file(join(cache, "bend2", name));
    if (sha256(bytes) !== digest) reject(`Bend pin mismatch: ${name}`);
    writeFileSync(join(dir, name), bytes);
  }
  return import(pathToFileURL(join(dir, "bend.ts")).href);
}

async function checkBook(bend: Bend, dir: string, proof: boolean): Promise<Book> {
  const book = bend.book_nil();
  const seen = new Map<string, string | null>();
  const entry = join(dir, proof ? "equivalence.bend" : "kernel.bend");
  try {
    await bend.book_load(book, entry, proof ? "" : "kernel", seen);
    bend.book_valid(book);
  } catch (error) {
    throw new TypeError(`Bend rejected ${entry}: ${bend.err_show(error)}`, { cause: error });
  }
  if (seen.size !== (proof ? 3 : 2) || seen.get(join(dir, "base.bend")) !== "" ||
      seen.get(join(dir, "kernel.bend")) !== "kernel" || (proof && seen.get(entry) !== "")) {
    reject("unexpected Bend import graph");
  }
  if (book.hols !== 0) reject("unfinished Bend book");
  // Base is pinned, and marks some of its own array functions unsafe.
  for (const [name, d] of Object.entries(book.tlds)) {
    if (d.$ === "Def" && !d.b && (d.u || d.i !== undefined || d.v === null || !d.e)) {
      reject(`unsafe, foreign or unchecked definition: ${name}`);
    }
  }
  return book;
}

interface Request {
  readonly kernel: string;
  readonly out: string;
  readonly cache: string;
  readonly trusted: string;
}

export async function checkCertificate(request: Request) {
  const { kernel, out, cache, trusted } = request;
  if (!/^[0-9a-f]{64}$/.test(trusted)) reject("expected a trusted SHA-256 commitment");
  const original = file(kernel);
  const runtime = file(join(out, "src/kernel.rt"));
  const specs = file(join(out, "specs/Lib.antt"));
  if (!original.equals(file(join(out, "validation/kernel.bend")))) reject("source copy mismatch");
  const commitment = sha256(`bend2rattle-scalar-v1\n${sha256(original)}\n${sha256(runtime)}\n${sha256(specs)}\n`);
  if (commitment !== trusted) reject("trusted commitment mismatch");
  const supplied = file(join(out, "validation/equivalence.bend"));
  for (const line of utf8(original).split("\n")) {
    if (/^import(?:\s|$)/.test(line.trim()) && !/^import Base\s*(?:#.*)?$/.test(line.trim())) {
      reject("only import Base is supported in the original kernel");
    }
  }
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "b2r-certificate-")));
  try {
    const bend = await pinned(cache, dir);
    writeFileSync(join(dir, "kernel.bend"), original);
    const source = inventory(bend, await checkBook(bend, dir, false));
    const { script, checked, projections } = reconstruct({ runtime: utf8(runtime), specs: utf8(specs) }, source);
    if (!supplied.equals(Buffer.from(script))) reject("certificate differs from reconstructed obligations");
    writeFileSync(join(dir, "equivalence.bend"), supplied);
    const book = await checkBook(bend, dir, true);
    const proofs = Object.keys(book.tlds).filter(k => /^check_ir\d+$/.test(k));
    if (proofs.length !== checked.length) reject("incomplete checked proof set");
    return { commitment, checked, projections, excluded: source.excluded };
  } finally {
    rmSync(dir, { recursive: true });
  }
}

function parse(argv: readonly string[]): Request {
  const usage = "usage: bun checker/check.ts --kernel ORIGINAL --out CRATE --trusted-sha256 HEX [--compiler-cache DIR]";
  const args = new Map<string, string>();
  for (let i = 0; i < argv.length; i += 2) {
    const key = argv[i];
    const value = argv[i + 1];
    if (!key || !value || args.has(key) || !["--kernel", "--out", "--trusted-sha256", "--compiler-cache"].includes(key)) {
      reject(usage);
    }
    args.set(key, value);
  }
  const home = process.env.XDG_CACHE_HOME || join(homedir(), ".cache");
  return {
    kernel: args.get("--kernel") ?? reject(usage),
    out: args.get("--out") ?? reject(usage),
    trusted: args.get("--trusted-sha256") ?? reject(usage),
    cache: args.get("--compiler-cache") ?? join(home, "bend2rattle", cacheKey),
  };
}

if (import.meta.main) {
  try {
    const report = await checkCertificate(parse(process.argv.slice(2)));
    console.log(`CHECKED scalar=${report.checked.length} projections=${report.projections} ${report.checked.join(",")}`);
    console.log(`EXCLUDED ${report.excluded.join(",") || "none"}`);
    console.log(`COMMITMENT ${report.commitment}`);
  } catch (error) {
    if (!(error instanceof Error)) throw error;
    console.error(error.message);
    process.exitCode = 1;
  }
}
