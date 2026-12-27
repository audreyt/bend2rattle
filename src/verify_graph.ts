import { isUtf8 } from "node:buffer";
import { mkdirSync, writeFileSync } from "node:fs";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { assertLocalImportsOnly, commonAncestralDir, importedPaths, sha256Hex } from "./loader.ts";
import { captureFile } from "./verify_report_inputs.ts";

export interface GraphInput {
  readonly kernel: string;
  readonly laws?: string;
  readonly bendInputs: Readonly<Record<string, string>>;
}

export function checkGraph(expected: GraphInput["bendInputs"], actual: GraphInput["bendInputs"]) {
  if (Object.keys(expected).length !== Object.keys(actual).length ||
      Object.entries(expected).some(([key, hash]) => !Object.hasOwn(actual, key) || actual[key] !== hash)) {
    throw new TypeError("Unexpected change in Bend source graph.");
  }
}

// Walk the original imports rather than treating receipt keys as filesystem
// paths. Only local files in the exact, previously translated graph can stage.
export function snapshot(input: GraphInput) {
  const kernel = resolve(input.kernel);
  const laws = input.laws && resolve(input.laws);
  const files = new Map<string, ReturnType<typeof captureFile>>();
  const paths = new Set([kernel, ...(laws ? [laws] : [])]);
  for (const file of paths) {
    const captured = captureFile(file, "bend-source");
    if (!isUtf8(captured.bytes)) throw new TypeError(`Invalid UTF-8 in ${file}`);
    files.set(file, captured);
    for (const path of importedPaths(captured.bytes.toString("utf8"))) {
      if (!/^\.{1,2}\/\S+\.bend$/.test(path)) throw new TypeError(`Expected a local Bend import: ${path}`);
      paths.add(resolve(dirname(file), path));
    }
  }
  const root = commonAncestralDir([...paths]);
  const key = (file: string) => relative(root, file).split(sep).join("/");
  const hashes = Object.fromEntries([...files].map(([file, src]) => [key(file), src.sha256]));
  checkGraph(input.bendInputs, hashes);
  const original = files.get(kernel);
  if (!original) throw new TypeError("Missing kernel in source graph.");
  const text = original.bytes.toString("utf8");
  return {
    kernel: text,
    assertUnchanged() {
      for (const file of files.values()) file.assertUnchanged();
    },
    stage(directory: string, changed = text) {
      const dest = (file: string) => {
        const rel = key(file);
        if (isAbsolute(rel) || rel.split("/").some(p => !p || p === "." || p === "..")) {
          throw new TypeError(`Invalid source path: ${rel}`);
        }
        return join(directory, rel);
      };
      const allowed = new Set([...paths].map(dest));
      if (JSON.stringify(importedPaths(changed)) !== JSON.stringify(importedPaths(text))) {
        throw new TypeError("A mutation cannot change the kernel import graph.");
      }
      for (const [file, src] of files) {
        const out = dest(file);
        const body = file === kernel ? Buffer.from(changed) : src.bytes;
        assertLocalImportsOnly(key(file), body.toString("utf8"), out, allowed);
        mkdirSync(dirname(out), { recursive: true });
        writeFileSync(out, body, { flag: "wx" });
      }
      return {
        kernel: dest(kernel), laws: laws ? dest(laws) : undefined,
        bendInputs: { ...hashes, [key(kernel)]: sha256Hex(changed) },
      };
    },
  };
}
