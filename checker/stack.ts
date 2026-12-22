// Bun has 18 MB for its main thread on macOS, and what ulimit says on Linux. It
// crashes if this limit is larger than the stack. So stay below both.
const DEEP = 'ulimit -S -s 20480 2>/dev/null || ulimit -S -s hard; size=$(ulimit -s); [ "$size" != unlimited ] && [ "$size" -lt 20480 ] || size=20480; BUN_JSC_maxPerThreadStackUsage=$((size * 819)) exec "$0" "$@"';

/**
 * Start this program again with a deeper stack, unless it has one. Bend counts down
 * both numbers to compare them, with a call for each step.
 */
export function deepen(script: string): void {
  if (process.env.BUN_JSC_maxPerThreadStackUsage) return;
  const { exitCode } = Bun.spawnSync(["bash", "-c", DEEP, process.execPath, script, ...process.argv.slice(2)], { stdio: ["inherit", "inherit", "inherit"] });
  process.exit(exitCode ?? 1);
}
