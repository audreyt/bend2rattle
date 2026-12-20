import { emitRattleCrate, type GeneratedFile } from "./emit_rattle.ts";
import type { LoadedBendBundle } from "./loader.ts";
import { Bend2RattleUnsupportedError as Unsupported } from "./unsupported.ts";
import { emitPointers, split } from "./closures_callbacks.ts";
import { dispatch } from "./closures_ir.ts";
import { Converter, sources } from "./closures_lower.ts";

export function emitClosures(bundle: LoadedBendBundle, crateName: string, wire?: string): {
  files: GeneratedFile[];
} {
  if (wire !== undefined && (!wire.trim() || /\b(unsafe|extern)\b/.test(wire))) {
    throw new Unsupported("closures", "provide a nonempty safe wire or omit --wire");
  }
  const { defs, callbacks } = split(sources(bundle));
  const converter = new Converter(bundle, defs);
  const kernel = defs.map(d => converter.lower(d));
  for (const c of callbacks) kernel.push(converter.lower(c.request), c.check);
  const ir = converter.families.finish(kernel);
  const { files, manifest } = emitRattleCrate(bundle, ir, { crateName, wireSource: wire });
  const file = (path: string) => {
    const target = files.find(f => f.relPath === path);
    if (!target) throw new Unsupported(path, "missing crate artifact");
    return target;
  };

  // The shared backend derives Copy for ordinary scalar enums. All ADTs
  // in this mode are affine environments. Fail closed on backend drift.
  const runtime = file("src/kernel.rt");
  for (const { shortName } of ir.adts) {
    const header = `pub enum ${shortName} {`;
    const derived = `#[derive(Clone, Copy)]\n${header}`;
    if (!runtime.content.includes(derived)) throw new Unsupported(shortName, "unknown environment layout");
    runtime.content = runtime.content.replace(derived, header);
  }
  if (callbacks.length) {
    file(wire ? "src/main.rt" : "src/lib.rt").content += wire ? "mod callbacks;\n" : "pub mod callbacks;\n";
    files.push({ relPath: "src/callbacks.rt", content: emitPointers(callbacks) });
  }
  const detail = {
    ...manifest,
    closure_conversion: ir.adts.map(a => ({
      name: a.shortName,
      apply: dispatch(a),
      sites: a.ctors.map(c => ({
        tag: c.shortName, fields: c.fields.map(f => f.type.kind === "Adt" ? f.type.name : f.type.kind),
      })),
    })),
    external_callbacks: callbacks.map(c => ({
      entry: c.entry, input: c.input.kind, output: c.output.kind,
      request: c.request.name, requires: c.requires, ensures: c.ensures, check: c.check.rustName,
      enforcement: "per invocation; unconfined Rust pointer, Rattle request and result gate",
    })),
  };
  file("bend2rattle.manifest.json").content = `${JSON.stringify(detail, null, 2)}\n`;
  return { files: files.sort((a, b) => a.relPath.localeCompare(b.relPath)) };
}
