import { realpathSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { file, pins, sha256 } from "./pins.ts";

// Bend 2.0.41 uses POSIX paths for both disk access and module names. On
// Windows only names use '/'. Keep realpath and seen keys native, including
// the drive, and convert back to Bend spelling before checking a module name.
// Apply only to the exact pinned source in memory, never to the shared cache.
const registered = new Set<string>();
export function bendURL(filename: string): string {
  if (process.platform === "win32") {
    const target = realpathSync(filename);
    if (!registered.has(target)) {
      Bun.plugin({
        name: "bend-windows-paths",
        setup(build) {
          build.onLoad({ filter: /[\\/]bend\.ts$/ }, ({ path }) => {
            if (resolve(path) !== target) return;
            const bytes = file(target);
            if (sha256(bytes) !== pins["bend.ts"]) throw new Error("Bend pin mismatch: bend.ts");
            const contents = bytes.toString("utf8")
              .replace('real.slice(0, real.lastIndexOf("/") + 1)', 'path.dirname(real) + path.sep')
              .replace('path.posix.resolve(dir, rel)', 'path.resolve(dir, rel)')
              .replace('fs.realpathSync(BEND_LIB) + "/"', 'fs.realpathSync(BEND_LIB) + path.sep')
              .replace('path.posix.relative(top, got))', 'path.relative(top, got)).split(path.sep).join("/")')
              .replace('path.posix.relative(dir, got)', 'path.relative(dir, got)');
            return { contents, loader: "ts" };
          });
        },
      });
      registered.add(target);
    }
  }
  return pathToFileURL(filename).href;
}
