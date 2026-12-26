import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { join, relative, resolve, sep } from "node:path";
import { sha256Hex } from "./loader.ts";
import { loadClients } from "./verify_clients.ts";
import type { AssuranceArtifact, AssuranceSourceInput } from "./verify_report.ts";
import { integrityFailure, VerifyFailure } from "./verify_report_refusal.ts";

function fileVersion(path: string) {
  const stat = statSync(path, { bigint: true });
  if (!stat.isFile()) throw new TypeError(`Expected a regular file: ${path}`);
  return `${stat.dev}:${stat.ino}:${stat.ctimeNs}:${stat.mtimeNs}:${stat.size}`;
}

export function captureFile(path: string, artifact: AssuranceArtifact) {
  const changed = (detail?: string) =>
    integrityFailure(artifact, `File changed during verification: ${path}${detail ? ` (${detail})` : ""}`, path);
  const read = () => {
    const version = fileVersion(path);
    const bytes = readFileSync(path);
    if (version !== fileVersion(path)) throw changed();
    return { version, bytes, sha256: sha256Hex(bytes) };
  };
  const { version, bytes, sha256 } = read();
  return {
    bytes, sha256,
    assertUnchanged() {
      let now: ReturnType<typeof read>;
      try {
        now = read();
      } catch (error) {
        if (error instanceof VerifyFailure) throw error;
        throw changed(error instanceof Error ? error.message : String(error));
      }
      if (now.version !== version || now.sha256 !== sha256) throw changed();
    },
  };
}

export function captureBendSource(path: string) {
  const snapshot = captureFile(path, "bend-source");
  const input: AssuranceSourceInput = { path, sha256: snapshot.sha256 };
  const suffix = resolve(path).split(sep).join("/");
  return {
    input,
    assertUnchanged: snapshot.assertUnchanged,
    assertInGraph(graph: Readonly<Record<string, string>>) {
      if (!Object.entries(graph).some(([key, sha256]) => sha256 === input.sha256 && suffix.endsWith(`/${key}`))) {
        throw integrityFailure("bend-source", `Bend input does not match the translated source graph: ${path}`, path);
      }
    },
  };
}

const wasmPath = "wasm/index.wasm";

/** The original crate is private. Do not use its manifest to decide what to hash. */
export function captureOutput(dir: string) {
  const inventory = () => readdirSync(dir, { recursive: true, withFileTypes: true }).flatMap(entry => {
    if (entry.isDirectory()) return [];
    const full = join(entry.parentPath, entry.name);
    if (!entry.isFile()) throw integrityFailure("generated-output", `Unexpected generated entry: ${full}`, full);
    return [relative(dir, full).split(sep).join("/")];
  }).sort();
  const paths = inventory();
  const outputs = new Map(paths.map(path => {
    const { sha256, assertUnchanged } = captureFile(join(dir, path), path === wasmPath ? "wasm-binary" : "generated-output");
    return [path, { sha256, assertUnchanged }] as const;
  }));
  const assertUnchanged = () => {
    const current = inventory();
    if (current.length !== paths.length || current.some((path, i) => path !== paths[i])) {
      throw integrityFailure("generated-output", "Generated file inventory changed during verification.");
    }
    for (const snapshot of outputs.values()) snapshot.assertUnchanged();
  };
  return {
    wasmSha256: outputs.get(wasmPath)?.sha256,
    assertUnchanged,
    check(expectedText: readonly string[], hasWasm: boolean): Readonly<Record<string, string>> {
      const expected = [...expectedText, ...(hasWasm ? [wasmPath] : [])].sort();
      if (expected.length !== paths.length || expected.some((path, i) => path !== paths[i])) {
        throw integrityFailure("generated-output", "Initial generated files did not match the fresh translation inventory.");
      }
      assertUnchanged();
      return Object.fromEntries([...outputs].filter(([path]) => path !== wasmPath).map(([path, { sha256 }]) => [path, sha256]));
    },
  };
}

export function stageClients(dir: string, privateDir: string) {
  const original = loadClients(dir);
  const plan = captureFile(join(dir, "clients.json"), "client-inputs");
  mkdirSync(privateDir);
  writeFileSync(join(privateDir, "clients.json"), plan.bytes);
  for (const { file, sha256 } of original.modules) {
    const path = join(dir, file);
    const { bytes, sha256: observed } = captureFile(path, "client-inputs");
    if (observed !== sha256) throw integrityFailure("client-inputs", `Client file changed: ${file}`, path);
    writeFileSync(join(privateDir, file), bytes);
  }
  const assertUnchanged = () => {
    plan.assertUnchanged();
    try {
      original.assertUnchanged();
    } catch (error) {
      throw integrityFailure("client-inputs", error instanceof Error ? error.message : String(error), dir);
    }
  };
  assertUnchanged();
  const clients = loadClients(privateDir);
  return {
    clients, manifestSha256: plan.sha256,
    assertUnchanged() {
      assertUnchanged();
      try {
        clients.assertUnchanged();
      } catch (error) {
        throw integrityFailure("client-inputs", error instanceof Error ? error.message : String(error), dir);
      }
    },
  };
}
