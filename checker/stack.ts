// Bun has 18 MB for its main thread on macOS, and what ulimit says on Linux. It
// crashes if this limit is larger than the stack. So stay below both.
const DEEP = 'ulimit -S -s 20480 2>/dev/null || ulimit -S -s hard; size=$(ulimit -s); [ "$size" != unlimited ] && [ "$size" -lt 20480 ] || size=20480; BUN_JSC_maxPerThreadStackUsage=$((size * 819)) exec "$0" "$@"';

export function checkerCommand(script: string): string[] {
  const cmd = [process.execPath, script, ...process.argv.slice(2)];
  // Windows has no ulimit. Keep Bun's native stack guard; never guess a larger limit.
  if (process.platform === "win32" || process.env.BUN_JSC_maxPerThreadStackUsage) return cmd;
  return ["bash", "-c", DEEP, ...cmd];
}

/** Bend counts down both numbers to compare them, with a call for each step. */
export function deepen(script: string): void {
  const cmd = checkerCommand(script);
  if (cmd[0] === process.execPath) return;
  // Replace the launcher. A signal to the CLI PID must reach the owner of
  // the job pool, rather than leave an orphan blocked on a deep check.
  const shell = Bun.which("bash");
  if (!shell || !process.execve) throw new TypeError("Cannot establish the Bend checker's deep stack.");
  process.execve(shell, cmd, process.env);
}
