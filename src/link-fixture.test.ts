import { expect } from "bun:test";
import { lstatSync, readFileSync, symlinkSync } from "node:fs";
import { basename, dirname, join, relative } from "node:path";

// Link to a file or its containing directory. A junction can only target
// the directory, so check that the same file is reachable through it.
export function linkFixture(file: string, link: string, type: "file" | "dir" = "file"): void {
  const directory = dirname(file);
  let throughLink = type === "dir" ? join(link, basename(file)) : link;
  try {
    symlinkSync(type === "dir" ? directory : file, link, type);
  } catch (error) {
    if (process.platform !== "win32" || !(error instanceof Error) ||
        !("code" in error) || error.code !== "EPERM") throw error;

    // Use the native junction command without putting the temp path in shell text.
    const cwd = dirname(link);
    const name = basename(link);
    const target = relative(cwd, directory);
    expect(name).toMatch(/^[\w.-]+$/);
    expect(target).toMatch(/^[\w.\\-]+$/);
    const result = Bun.spawnSync(["cmd.exe", "/d", "/c", "mklink", "/J", name, target], {
      cwd, env: process.env, stdin: "ignore", stderr: "pipe", timeout: 5_000,
    });
    expect(result.exitCode, result.stderr.toString()).toBe(0);
    throughLink = join(link, basename(file));
  }
  expect(lstatSync(link).isSymbolicLink()).toBe(true);
  expect(readFileSync(throughLink)).toEqual(readFileSync(file));
}
