// Use Bend's own runtime with the same Windows import paths as the CLI.
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { bendURL } from "../checker/bend-paths.ts";
import { defaultLock, resolveCompilerCache } from "../src/loader.ts";

const { compilerDir } = resolveCompilerCache(defaultLock);
await import(bendURL(join(compilerDir, "bend2/bend.ts")));
await import(pathToFileURL(join(compilerDir, "bend2/main.ts")).href);
