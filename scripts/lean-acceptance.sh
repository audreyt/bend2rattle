#!/usr/bin/env bash
# Black-box acceptance suite for `b2r lean` (bend2rattle 0.3.0).
#
# Shared CLI contract under test:
#   b2r lean --kernel FILE.bend [--laws FILE.bend] [--proof PROOF.bend] \
#            --out FRESH_DIR [--check] [--json]
#
# Required cases enforce the shared contract (valid transfer/permissions/hypotheses/lists,
# independent `lake build`, false controls, deliberate missing proof obligations,
# altered output + never-execute-edited-file, source freshness, symlink/nonempty-dir
# refusals, hostile names, stale `.olean`, bad flags/duplicates, missing Lean
# executable, and clear refusal of out-of-scope/unsupported IR).
#
# Exploratory cases probe features beyond the minimum required surface. An
# exploratory probe may either be supported (in which case it MUST still satisfy
# all soundness checks, `--check`, and `lake build`) or cleanly rejected. Any
# unsound exit-0 result in an exploratory case is a hard failure.

set -euo pipefail
export LC_ALL=C
export BEND_NO_TELEMETRY=1

usage() {
  cat <<'EOF'
usage: bash scripts/lean-acceptance.sh [options]

Options:
  --required-only       Run only required acceptance cases
  --strict-exploratory  Also fail if any exploratory feature probe is rejected
  --keep-work           Preserve the temporary working directory on exit
  -h, --help            Show this help message

Environment overrides:
  B2R_TIMEOUT=<sec>     Per-invocation timeout for `b2r lean` (default: 180)
  LAKE_TIMEOUT=<sec>    Timeout for clean `lake build` checks (default: 240)
  QUICK_TIMEOUT=<sec>   Timeout for fast rejection checks (default: 45)
EOF
}

REQUIRED_ONLY=0
STRICT_EXPLORATORY=0
KEEP_WORK=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --required-only) REQUIRED_ONLY=1 ;;
    --strict-exploratory) STRICT_EXPLORATORY=1 ;;
    --keep-work) KEEP_WORK=1 ;;
    -h|--help) usage; exit 0 ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
  shift
done

B2R_TIMEOUT="${B2R_TIMEOUT:-180}"
LAKE_TIMEOUT="${LAKE_TIMEOUT:-240}"
QUICK_TIMEOUT="${QUICK_TIMEOUT:-45}"

REPO_ROOT=$(cd "$(dirname "$0")/.." && pwd -P)
FIXTURES="$REPO_ROOT/scripts/lean-fixtures"
CLI_ENTRY="$REPO_ROOT/src/cli.ts"

work_raw=$(mktemp -d "${TMPDIR:-/tmp}/b2r-lean-acceptance.XXXXXXXX")
work=$(cd "$work_raw" && pwd -P)
mkdir -p "$work/tmp" "$work/bend-lib" "$work/logs"
export BEND_LIB="${BEND_LIB:-$work/bend-lib}"
REAL_XDG_CACHE="${XDG_CACHE_HOME:-$HOME/.cache}"

# shellcheck disable=SC2329
cleanup() {
  if [[ $KEEP_WORK -eq 0 ]]; then
    rm -rf "$work"
  else
    echo "Kept work directory: $work"
  fi
}
trap cleanup EXIT

# Portable wall-clock timeout wrapper so every external command has a hard bound.
TIMEOUT_TOOL=""
if command -v timeout >/dev/null 2>&1; then
  TIMEOUT_TOOL="timeout"
elif command -v gtimeout >/dev/null 2>&1; then
  TIMEOUT_TOOL="gtimeout"
fi

run_timed() {
  local secs=$1
  shift
  if [[ -n "$TIMEOUT_TOOL" ]]; then
    "$TIMEOUT_TOOL" "${secs}s" "$@"
  else
    bun -e '
      const secs = Number(process.argv[1]);
      const cmd = process.argv.slice(2);
      const proc = Bun.spawn(cmd, { stdin: "inherit", stdout: "inherit", stderr: "inherit" });
      let timedOut = false;
      const timer = setTimeout(() => {
        timedOut = true;
        try { proc.kill("SIGKILL"); } catch {}
      }, secs * 1000);
      const code = await proc.exited;
      clearTimeout(timer);
      process.exit(timedOut ? 124 : code);
    ' "$secs" "$@"
  fi
}

# Prerequisite checks (never skip required verification silently).
if ! command -v bun >/dev/null 2>&1; then
  echo "ERROR: bun is required on PATH." >&2
  exit 2
fi
if ! command -v lean >/dev/null 2>&1 || ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: lean and lake (v4.37.1) must be available on PATH to run lean-acceptance.sh." >&2
  exit 2
fi
for required_path in \
  "$CLI_ENTRY" \
  "$REPO_ROOT/examples/transfer/kernel.bend" \
  "$REPO_ROOT/examples/permissions/kernel.bend" \
  "$REPO_ROOT/examples/lists/kernel.bend" \
  "$REPO_ROOT/examples/lists/LAWS.bend" \
  "$FIXTURES/hypotheses/kernel.bend" \
  "$FIXTURES/missing-proof/kernel.bend" \
  "$FIXTURES/hostile-names/kernel.bend" \
  "$FIXTURES/unsupported/unsafe_loop.bend"
do
  if [[ ! -f "$required_path" ]]; then
    echo "ERROR: missing required repository file: $required_path" >&2
    exit 2
  fi
done

BUN_VER=$(run_timed 10 bun --version)
LEAN_VER=$(run_timed 15 lean --version | head -n 1)
LAKE_VER=$(run_timed 15 lake --version | head -n 1)
echo "bend2rattle lean acceptance suite"
echo "  repo: $REPO_ROOT"
echo "  work: $work"
echo "  bun:  $BUN_VER"
echo "  lean: $LEAN_VER"
echo "  lake: $LAKE_VER"

if ! (cd "$REPO_ROOT" && run_timed 15 bun -e '
  import { defaultLock, resolveCompilerCache } from "./src/loader.ts";
  resolveCompilerCache(defaultLock);
') >/dev/null 2>"$work/logs/bend_cache.err"; then
  echo "ERROR: pinned Bend compiler cache is not installed or invalid (run \`bun run setup\` first)." >&2
  cat "$work/logs/bend_cache.err" >&2
  exit 2
fi

# Counters & results tracking.
REQ_PASS=0
REQ_FAIL=0
EXP_SUPPORTED=0
EXP_REJECTED=0
EXP_UNSOUND=0

REQ_FAILURES=()
EXP_SUPPORTED_LIST=()
EXP_REJECTED_LIST=()
EXP_UNSOUND_LIST=()

print_excerpt() {
  local file=$1
  if [[ -s "$file" ]]; then
    head -n 20 "$file" | sed 's/^/    | /'
  fi
}

pass_req() {
  local name=$1
  local detail=${2:-}
  REQ_PASS=$((REQ_PASS + 1))
  if [[ -n "$detail" ]]; then
    printf '[REQUIRED PASS] %s (%s)\n' "$name" "$detail"
  else
    printf '[REQUIRED PASS] %s\n' "$name"
  fi
}

fail_req() {
  local name=$1
  local reason=$2
  local log_file=${3:-}
  REQ_FAIL=$((REQ_FAIL + 1))
  REQ_FAILURES+=("$name: $reason")
  printf '[REQUIRED FAIL] %s: %s\n' "$name" "$reason"
  if [[ -n "$log_file" ]]; then
    print_excerpt "$log_file"
  fi
}

exp_supported() {
  local name=$1
  local detail=${2:-}
  EXP_SUPPORTED=$((EXP_SUPPORTED + 1))
  EXP_SUPPORTED_LIST+=("$name")
  if [[ -n "$detail" ]]; then
    printf '[EXPLORATORY SUPPORTED] %s (%s)\n' "$name" "$detail"
  else
    printf '[EXPLORATORY SUPPORTED] %s\n' "$name"
  fi
}

exp_rejected() {
  local name=$1
  local detail=${2:-}
  EXP_REJECTED=$((EXP_REJECTED + 1))
  EXP_REJECTED_LIST+=("$name")
  if [[ -n "$detail" ]]; then
    printf '[EXPLORATORY REJECTED]  %s (%s)\n' "$name" "$detail"
  else
    printf '[EXPLORATORY REJECTED]  %s\n' "$name"
  fi
}

exp_unsound() {
  local name=$1
  local reason=$2
  local log_file=${3:-}
  EXP_UNSOUND=$((EXP_UNSOUND + 1))
  EXP_UNSOUND_LIST+=("$name: $reason")
  printf '[EXPLORATORY UNSOUND]   %s: %s\n' "$name" "$reason"
  if [[ -n "$log_file" ]]; then
    print_excerpt "$log_file"
  fi
}

# Build a minimal PATH directory containing `bun` and standard POSIX tools,
# explicitly excluding `lean`, `lake`, `elan`, and Lean toolchain binaries.
NO_LEAN_BIN="$work/no-lean-bin"
mkdir -p "$NO_LEAN_BIN" "$work/empty-home" "$work/empty-elan"
ln -sf "$(command -v bun)" "$NO_LEAN_BIN/bun"
for tool in sh bash env dirname basename mkdir rm cp mv cat ls mktemp uname tr sed awk grep find chmod touch head tail wc sort cmp diff; do
  if tool_path=$(command -v "$tool" 2>/dev/null); then
    ln -sf "$tool_path" "$NO_LEAN_BIN/$tool"
  fi
done
if env -i PATH="$NO_LEAN_BIN" sh -c 'command -v lean >/dev/null 2>&1 || command -v lake >/dev/null 2>&1'; then
  echo "ERROR: failed to isolate PATH from lean/lake." >&2
  exit 2
fi

# Run `b2r lean` capturing stdout, stderr, and exit code into variables.
LAST_RC=0
LAST_OUT=""
LAST_ERR=""

run_b2r() {
  local secs=$1
  local tag=$2
  shift 2
  LAST_OUT="$work/logs/${tag}.out"
  LAST_ERR="$work/logs/${tag}.err"
  set +e
  (
    cd "$REPO_ROOT"
    run_timed "$secs" bun "$CLI_ENTRY" lean "$@"
  ) >"$LAST_OUT" 2>"$LAST_ERR"
  LAST_RC=$?
  set -e
}

run_b2r_no_lean() {
  local secs=$1
  local tag=$2
  shift 2
  LAST_OUT="$work/logs/${tag}.out"
  LAST_ERR="$work/logs/${tag}.err"
  set +e
  (
    cd "$REPO_ROOT"
    run_timed "$secs" env -i \
      PATH="$NO_LEAN_BIN" \
      HOME="$work/empty-home" \
      ELAN_HOME="$work/empty-elan" \
      XDG_CACHE_HOME="$REAL_XDG_CACHE" \
      BEND_LIB="$BEND_LIB" \
      BEND_NO_TELEMETRY=1 \
      TMPDIR="$work/tmp" \
      LC_ALL=C \
      bun "$CLI_ENTRY" lean "$@"
  ) >"$LAST_OUT" 2>"$LAST_ERR"
  LAST_RC=$?
  set -e
}

run_b2r_with_lean_path() {
  local secs=$1
  local tag=$2
  local lean_path_val=$3
  shift 3
  LAST_OUT="$work/logs/${tag}.out"
  LAST_ERR="$work/logs/${tag}.err"
  set +e
  (
    cd "$REPO_ROOT"
    LEAN_PATH="$lean_path_val" run_timed "$secs" bun "$CLI_ENTRY" lean "$@"
  ) >"$LAST_OUT" 2>"$LAST_ERR"
  LAST_RC=$?
  set -e
}

# Locate B2R.lean inside an output dir (handles $out/B2R.lean or a single nested B2R.lean outside .lake).
find_b2r_lean() {
  local out_dir=$1
  if [[ -e "$out_dir/B2R.lean" || -L "$out_dir/B2R.lean" ]]; then
    printf '%s\n' "$out_dir/B2R.lean"
    return 0
  fi
  local matches=()
  while IFS= read -r line; do
    [[ -n "$line" ]] && matches+=("$line")
  done < <(find "$out_dir" -path "$out_dir/.lake" -prune -o -name 'B2R.lean' -print)
  if [[ ${#matches[@]} -eq 1 ]]; then
    printf '%s\n' "${matches[0]}"
    return 0
  fi
  return 1
}

# Static Lean project & soundness verifier (comment/string/guillemet aware; zero theorem-name assumptions).
verify_lean_project_static() {
  local out_dir=$1
  local min_laws=$2
  local err_file=$3
  # shellcheck disable=SC2016
  run_timed 20 bun -e '
    import { existsSync, lstatSync, readdirSync, readFileSync } from "node:fs";
    import { join } from "node:path";

    const [outDir, minLawsRaw] = process.argv.slice(1);
    const minLaws = Number(minLawsRaw);

    const fail = (msg) => {
      console.error(msg);
      process.exit(1);
    };

    if (!existsSync(outDir)) fail(`output directory missing: ${outDir}`);
    const outStat = lstatSync(outDir);
    if (outStat.isSymbolicLink() || !outStat.isDirectory()) {
      fail(`output path is not a real directory: ${outDir}`);
    }

    // Locate B2R.lean (either root B2R.lean or single non-.lake B2R.lean).
    const findB2R = (dir) => {
      const rootCandidate = join(dir, "B2R.lean");
      if (existsSync(rootCandidate)) return [rootCandidate];
      const found = [];
      const walk = (cur) => {
        for (const entry of readdirSync(cur, { withFileTypes: true })) {
          if (entry.name === ".lake") continue;
          const full = join(cur, entry.name);
          if (entry.isDirectory()) walk(full);
          else if (entry.name === "B2R.lean") found.push(full);
        }
      };
      walk(dir);
      return found;
    };

    const b2rMatches = findB2R(outDir);
    if (b2rMatches.length !== 1) {
      fail(`expected exactly one B2R.lean in ${outDir}, found ${b2rMatches.length}`);
    }
    const b2rPath = b2rMatches[0];
    const b2rStat = lstatSync(b2rPath);
    if (b2rStat.isSymbolicLink() || !b2rStat.isFile()) {
      fail(`B2R.lean is not a regular file: ${b2rPath}`);
    }
    const raw = readFileSync(b2rPath, "utf8");
    if (!raw.trim()) fail(`B2R.lean is empty: ${b2rPath}`);

    // Strip Lean line comments (--), nested block comments (/- ... -/), strings ("..."),
    // char literals, and replace guillemet identifiers («...») with IDENT.
    const stripLean = (src) => {
      let out = "";
      let i = 0;
      const n = src.length;
      const isIdentChar = (c) => /[A-Za-z0-9_\x27?!]/.test(c);
      while (i < n) {
        const ch = src[i];
        const next = i + 1 < n ? src[i + 1] : "";
        // Line comment
        if (ch === "-" && next === "-") {
          while (i < n && src[i] !== "\n") { out += " "; i++; }
          continue;
        }
        // Nested block comment
        if (ch === "/" && next === "-") {
          let depth = 1;
          out += "  ";
          i += 2;
          while (i < n && depth > 0) {
            if (src[i] === "/" && i + 1 < n && src[i + 1] === "-") {
              depth++; out += "  "; i += 2;
            } else if (src[i] === "-" && i + 1 < n && src[i + 1] === "/") {
              depth--; out += "  "; i += 2;
            } else if (src[i] === "\n") {
              out += "\n"; i++;
            } else {
              out += " "; i++;
            }
          }
          continue;
        }
        // String literal
        if (ch === "\"") {
          out += " ";
          i++;
          while (i < n) {
            if (src[i] === "\\" && i + 1 < n) {
              out += src[i + 1] === "\n" ? "\n" : "  ";
              i += 2;
              continue;
            }
            if (src[i] === "\"") { out += " "; i++; break; }
            out += src[i] === "\n" ? "\n" : " ";
            i++;
          }
          continue;
        }
        // Guillemet-escaped identifier «...» -> neutral IDENT placeholder
        if (ch === "\u00ab") {
          out += "IDENT";
          i++;
          while (i < n && src[i] !== "\u00bb") {
            if (src[i] === "\n") out += "\n";
            i++;
          }
          if (i < n && src[i] === "\u00bb") i++;
          continue;
        }
        // Char literal (only when not following an identifier char, so prime `x\x27` stays intact)
        if (ch === "\x27" && (i === 0 || !isIdentChar(src[i - 1]))) {
          if (i + 2 < n && src[i + 1] === "\\" && i + 3 < n && src[i + 3] === "\x27") {
            out += "    "; i += 4; continue;
          }
          if (i + 2 < n && src[i + 1] !== "\n" && src[i + 1] !== "\\" && src[i + 2] === "\x27") {
            out += "   "; i += 3; continue;
          }
        }
        out += ch;
        i++;
      }
      return out;
    };

    const clean = stripLean(raw);

    if (!/^\s*import\s+Std(?:\s|$)/m.test(clean)) {
      fail("B2R.lean is missing required `import Std`");
    }
    if (!/^\s*namespace\s+B2R(?:\s|$)/m.test(clean)) {
      fail("B2R.lean is missing required `namespace B2R`");
    }
    if (/^\s*import\s+Mathlib(?:\.|\s|$)/m.test(clean)) {
      fail("B2R.lean must not import Mathlib");
    }

    const forbiddenTokens = [
      "sorry",
      "admit",
      "axiom",
      "unsafe",
      "partial",
      "native_decide",
      "implemented_by",
      "extern",
      "initialize",
      "builtin_initialize",
      "sorryAx",
      "ofReduceBool",
      "trustCompiler",
    ];
    for (const tok of forbiddenTokens) {
      const re = new RegExp(`(?:^|[^A-Za-z0-9_\x27?!])${tok}(?=$|[^A-Za-z0-9_\x27?!])`);
      if (re.test(clean)) {
        fail(`B2R.lean contains forbidden Lean construct: ${tok}`);
      }
    }
    if (/(?:^|[^A-Za-z0-9_\x27?!])#eval(?=$|[^A-Za-z0-9_\x27?!])/.test(clean)) {
      fail("B2R.lean contains forbidden `#eval`");
    }
    if (/(?:^|[^A-Za-z0-9_\x27?!])\?_(?=$|[^A-Za-z0-9_\x27?!])/.test(clean)) {
      fail("B2R.lean contains forbidden proof hole `?_`");
    }

    // Count top-level theorem/lemma/example obligations (no dependence on names).
    const thmMatches = clean.match(/^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)*(?:theorem|lemma|example)\b/gm) ?? [];
    if (thmMatches.length < minLaws) {
      fail(`B2R.lean has ${thmMatches.length} theorem/lemma declaration(s), expected at least ${minLaws}`);
    }

    // Verify Lake project files (lakefile.toml or lakefile.lean; no Mathlib dependency).
    const lakeToml = join(outDir, "lakefile.toml");
    const lakeLean = join(outDir, "lakefile.lean");
    let hasLakefile = false;
    for (const [lf, kind] of [[lakeToml, "toml"], [lakeLean, "lean"]]) {
      if (!existsSync(lf)) continue;
      const st = lstatSync(lf);
      if (st.isSymbolicLink() || !st.isFile()) fail(`${lf} is not a regular file`);
      hasLakefile = true;
      const text = readFileSync(lf, "utf8");
      const stripped = kind === "lean"
        ? stripLean(text)
        : text.replace(/#[^\n]*/g, "");
      if (/\bmathlib\b/i.test(stripped)) {
        fail(`${lf} unexpectedly references Mathlib`);
      }
    }
    if (!hasLakefile) {
      fail(`missing lakefile.toml or lakefile.lean in ${outDir}`);
    }

    const tc = join(outDir, "lean-toolchain");
    if (existsSync(tc)) {
      const st = lstatSync(tc);
      if (st.isSymbolicLink() || !st.isFile()) fail("lean-toolchain is not a regular file");
      const tcText = readFileSync(tc, "utf8").trim();
      if (!tcText.includes("4.37.1")) {
        fail(`lean-toolchain does not target 4.37.1: ${tcText}`);
      }
    }
  ' "$out_dir" "$min_laws" 2>"$err_file"
}

# Independently compile a clean copy of the generated Lean project via `lake build`
# and verify a non-empty `B2R.olean` is emitted.
LAST_LAKE_OLEAN=""
verify_lake_build() {
  local src_dir=$1
  local dest_dir=$2
  local log_file=$3
  LAST_LAKE_OLEAN=""
  rm -rf "$dest_dir"
  cp -R "$src_dir" "$dest_dir"
  rm -rf "$dest_dir/.lake"
  set +e
  (
    cd "$dest_dir"
    unset LEAN_PATH
    run_timed "$LAKE_TIMEOUT" lake build
  ) >"$log_file" 2>&1
  local rc=$?
  set -e
  if [[ $rc -ne 0 ]]; then
    return 1
  fi
  local olean=""
  if [[ -d "$dest_dir/.lake" ]]; then
    olean=$(find "$dest_dir/.lake" -name 'B2R.olean' -type f -size +0c | head -n 1 || true)
  fi
  if [[ -z "$olean" ]]; then
    echo "lake build exited 0 but did not produce a non-empty B2R.olean under .lake/" >>"$log_file"
    return 1
  fi
  LAST_LAKE_OLEAN="$olean"
  return 0
}

# Parse JSON object on stdout without assuming specific field names.
verify_json_object() {
  local file=$1
  local err_file=$2
  run_timed 10 bun -e '
    import { readFileSync } from "node:fs";
    const text = readFileSync(process.argv[1], "utf8").trim();
    if (!text) { console.error("empty stdout for --json"); process.exit(1); }
    const val = JSON.parse(text);
    if (typeof val !== "object" || val === null || Array.isArray(val)) {
      console.error("expected a JSON object on stdout for --json");
      process.exit(1);
    }
  ' "$file" 2>"$err_file"
}

# Remove the last theorem/lemma/example block from B2R.lean (preserving trailing `end B2R`),
# with zero dependence on exact theorem names or formatting.
delete_last_theorem() {
  local b2r_path=$1
  run_timed 10 bun -e '
    import { readFileSync, writeFileSync } from "node:fs";
    const path = process.argv[1];
    const src = readFileSync(path, "utf8");
    const lines = src.split("\n");
    let blockDepth = 0;
    let lastThmLine = -1;
    let endNamespaceLine = -1;
    for (let idx = 0; idx < lines.length; idx++) {
      const line = lines[idx];
      if (blockDepth === 0) {
        if (/^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)*(?:theorem|lemma|example)\b/.test(line)) {
          lastThmLine = idx;
        }
        if (/^\s*end\s+B2R(?:\s|$|--)/.test(line)) {
          endNamespaceLine = idx;
        }
      }
      // Track block comment depth conservatively across lines (ignoring line comments).
      let i = 0;
      let inStr = false;
      while (i < line.length) {
        if (!inStr && blockDepth === 0 && line[i] === "-" && line[i + 1] === "-") break;
        if (blockDepth === 0 && line[i] === "\"") {
          inStr = !inStr; i++; continue;
        }
        if (inStr && line[i] === "\\") { i += 2; continue; }
        if (!inStr) {
          if (line[i] === "/" && line[i + 1] === "-") { blockDepth++; i += 2; continue; }
          if (blockDepth > 0 && line[i] === "-" && line[i + 1] === "/") { blockDepth--; i += 2; continue; }
        }
        i++;
      }
    }
    if (lastThmLine < 0) {
      console.error("no theorem/lemma/example declaration found to delete");
      process.exit(1);
    }
    const cutEnd = endNamespaceLine > lastThmLine ? endNamespaceLine : lines.length;
    const edited = [...lines.slice(0, lastThmLine), ...lines.slice(cutEnd)].join("\n");
    if (edited.length >= src.length) {
      console.error("failed to shrink B2R.lean when deleting last theorem");
      process.exit(1);
    }
    writeFileSync(path, edited);
  ' "$b2r_path"
}

# Portable future timestamp setter (+1 hour) using Bun instead of BSD/GNU-divergent `touch -d`.
touch_future() {
  run_timed 10 bun -e '
    import { utimesSync } from "node:fs";
    const future = new Date(Date.now() + 3600_000);
    for (const p of process.argv.slice(1)) utimesSync(p, future, future);
  ' "$@"
}

# Helper for positive required end-to-end case: emit + static scan + --check + clean lake build.
# Optional 4th arg: variable name to receive the clean lake build copy path.
# Optional 5th arg: variable name to receive the built B2R.olean path.
run_required_positive() {
  local name=$1
  local out_dir=$2
  local min_laws=$3
  local lake_var=$4
  local olean_var=$5
  shift 5
  local cli_args=("$@")

  run_b2r "$B2R_TIMEOUT" "${name}_emit" "${cli_args[@]}" --out "$out_dir"
  if [[ $LAST_RC -ne 0 ]]; then
    fail_req "$name" "b2r lean exited $LAST_RC during emission" "$LAST_ERR"
    return 1
  fi

  local static_err="$work/logs/${name}_static.err"
  if ! verify_lean_project_static "$out_dir" "$min_laws" "$static_err"; then
    fail_req "$name" "static Lean soundness/layout check failed" "$static_err"
    return 1
  fi

  run_b2r "$B2R_TIMEOUT" "${name}_check" "${cli_args[@]}" --out "$out_dir" --check
  if [[ $LAST_RC -ne 0 ]]; then
    fail_req "$name" "b2r lean --check failed on freshly generated output (exit $LAST_RC)" "$LAST_ERR"
    return 1
  fi

  local lake_dir="$work/lake_${name}"
  local lake_log="$work/logs/${name}_lake.log"
  if ! verify_lake_build "$out_dir" "$lake_dir" "$lake_log"; then
    fail_req "$name" "clean lake build failed" "$lake_log"
    return 1
  fi

  if [[ -n "$lake_var" ]]; then
    printf -v "$lake_var" '%s' "$lake_dir"
  fi
  if [[ -n "$olean_var" ]]; then
    printf -v "$olean_var" '%s' "$LAST_LAKE_OLEAN"
  fi

  pass_req "$name" "emit + static + --check + lake build OK"
  return 0
}

# Helper for exploratory Bend feature probes:
#   - exit 0 + full soundness/check/lake build => EXPLORATORY SUPPORTED
#   - exit 0 + ANY soundness/check/lake failure => EXPLORATORY UNSOUND (hard failure!)
#   - exit != 0 (clean refusal) => EXPLORATORY REJECTED
run_exploratory_feature() {
  local name=$1
  local min_laws=$2
  shift 2
  local cli_args=("$@")
  local out_dir="$work/exp_${name}"

  run_b2r "$B2R_TIMEOUT" "exp_${name}_emit" "${cli_args[@]}" --out "$out_dir"
  if [[ $LAST_RC -ne 0 ]]; then
    local reason
    reason=$(head -n 1 "$LAST_ERR" 2>/dev/null || true)
    if [[ -z "$reason" ]]; then
      reason=$(head -n 1 "$LAST_OUT" 2>/dev/null || true)
    fi
    exp_rejected "$name" "exit=$LAST_RC${reason:+: ${reason:0:100}}"
    return 0
  fi

  local static_err="$work/logs/exp_${name}_static.err"
  if ! verify_lean_project_static "$out_dir" "$min_laws" "$static_err"; then
    exp_unsound "$name" "exited 0 but failed static Lean soundness/layout check" "$static_err"
    return 0
  fi

  run_b2r "$B2R_TIMEOUT" "exp_${name}_check" "${cli_args[@]}" --out "$out_dir" --check
  if [[ $LAST_RC -ne 0 ]]; then
    exp_unsound "$name" "exited 0 on emit but failed --check (exit $LAST_RC)" "$LAST_ERR"
    return 0
  fi

  local lake_dir="$work/lake_exp_${name}"
  local lake_log="$work/logs/exp_${name}_lake.log"
  if ! verify_lake_build "$out_dir" "$lake_dir" "$lake_log"; then
    exp_unsound "$name" "exited 0 on emit but failed clean lake build" "$lake_log"
    return 0
  fi

  exp_supported "$name" "emit + static + --check + lake build OK"
}

echo
echo "=== REQUIRED ACCEPTANCE CASES ==="

# ---------------------------------------------------------------------------
# 1. Valid Primary Controls: examples/transfer & examples/permissions
# ---------------------------------------------------------------------------
TRANSFER_OUT="$work/transfer_proof"
TRANSFER_LAKE=""
TRANSFER_OLEAN=""
TRANSFER_OK=0
if run_required_positive \
  "req_transfer_proof" "$TRANSFER_OUT" 1 TRANSFER_LAKE TRANSFER_OLEAN \
  --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
  --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
  --proof "$REPO_ROOT/examples/transfer/PROOF.bend"
then
  TRANSFER_OK=1
fi

run_required_positive \
  "req_transfer_lean_only" "$work/transfer_lean_only" 1 "" "" \
  --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
  --laws "$REPO_ROOT/examples/transfer/LAWS.bend" || true

run_required_positive \
  "req_transfer_kernel_only" "$work/transfer_kernel_only" 0 "" "" \
  --kernel "$REPO_ROOT/examples/transfer/kernel.bend" || true

# A successful receipt must describe the actual check, not just the input.
verify_lean_receipt() {
  bun -e '
    const r = await Bun.file(process.argv[1]).json();
    const expected = Number(process.argv[3]);
    if (r.ok !== true || r.mode !== process.argv[2] || r.check?.ok !== true ||
        r.check.leanVersion !== "4.37.1" || r.check.expectedLaws !== expected ||
        r.check.checkedLaws !== expected || !Array.isArray(r.check.axioms) ||
        r.check.axioms.some(a => !["propext", "Quot.sound", "Classical.choice"].includes(a)) ||
        r.claims?.mathlibChecked !== false || r.claims?.bendReadBackChecked !== false)
      throw Error("incomplete or misleading Lean receipt");
  ' "$1" "$2" "$3"
}
json_out="$work/transfer_json"
run_b2r "$B2R_TIMEOUT" "req_failed_receipt" --json --kernel "$work/missing.bend" --out "$work/not-emitted"
if [[ $LAST_RC -ne 2 || -e "$work/not-emitted" ]] || ! bun -e '
  const r = await Bun.file(process.argv[1]).json();
  if (r.ok !== false || r.claims?.leanElaborated !== false ||
      r.claims?.axiomsChecked !== false || !r.note.startsWith("No successful Lean verification"))
    throw Error("failure receipt must not claim success");
' "$LAST_OUT"; then
  fail_req "req_failed_receipt" "misleading failure receipt or unexpected output" "$LAST_OUT"
else
  pass_req "req_failed_receipt" "no verification claim on failed input"
fi
run_b2r "$B2R_TIMEOUT" "req_transfer_json_emit" \
  --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
  --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
  --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
  --out "$json_out" --json
if [[ $LAST_RC -ne 0 ]]; then
  fail_req "req_transfer_json" "b2r lean --json exited $LAST_RC" "$LAST_ERR"
elif ! verify_json_object "$LAST_OUT" "$work/logs/req_transfer_json_parse.err"; then
  fail_req "req_transfer_json" "stdout of --json emit was not a valid JSON object" "$work/logs/req_transfer_json_parse.err"
elif ! verify_lean_project_static "$json_out" 1 "$work/logs/req_transfer_json_static.err"; then
  fail_req "req_transfer_json" "static check failed on --json output" "$work/logs/req_transfer_json_static.err"
else
  json_emit_receipt=$LAST_OUT
  run_b2r "$B2R_TIMEOUT" "req_transfer_json_check" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$json_out" --check --json
  if [[ $LAST_RC -ne 0 ]]; then
    fail_req "req_transfer_json" "b2r lean --check --json exited $LAST_RC" "$LAST_ERR"
  elif ! verify_json_object "$LAST_OUT" "$work/logs/req_transfer_json_check_parse.err"; then
    fail_req "req_transfer_json" "stdout of --check --json was not a valid JSON object" "$work/logs/req_transfer_json_check_parse.err"
  elif ! verify_lean_receipt "$LAST_OUT" check 1 || ! verify_lean_receipt "$json_emit_receipt" publish 1; then
    fail_req "req_transfer_json" "incorrect verification receipt" "$LAST_OUT"
  else
    pass_req "req_transfer_json" "emit --json and --check --json valid JSON objects"
  fi
fi

PERM_OUT="$work/permissions_proof"
PERM_OLEAN=""
PERM_OK=0
if run_required_positive \
  "req_permissions_proof" "$PERM_OUT" 3 "" PERM_OLEAN \
  --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
  --laws "$REPO_ROOT/examples/permissions/LAWS.bend" \
  --proof "$REPO_ROOT/examples/permissions/PROOF.bend"
then
  PERM_OK=1
fi

# A theorem about the wrong program can be true. Cross-check the emitted
# examples independently and require a semantic failure for a no-op transfer.
audit_generated() {
  local src="$REPO_ROOT/examples/$1"
  run_timed "$B2R_TIMEOUT" bun "$REPO_ROOT/checker/lean_audit.ts" \
    --kernel "$src/kernel.bend" --laws "$src/LAWS.bend" \
    --contract "$FIXTURES/$1.json" --lean "$2" --json
}
if [[ $TRANSFER_OK -eq 1 && $PERM_OK -eq 1 ]]; then
  audit_generated transfer "$TRANSFER_OUT" > "$work/logs/transfer-audit.json"
  audit_generated permissions "$PERM_OUT" > "$work/logs/permissions-audit.json"
  pass_req "req_audit_originals" "finite Bend vs Lean checks on both generated modules"
  mkdir "$work/noop"
  sed 's/(payer - amount) (payee + amount)/payer payee/' \
    "$TRANSFER_OUT/B2R.lean" > "$work/noop/B2R.lean"
  if cmp -s "$TRANSFER_OUT/B2R.lean" "$work/noop/B2R.lean"; then
    echo "no-op mutation did not apply" >&2
    exit 1
  fi
  (cd "$work/noop" && run_timed "$B2R_TIMEOUT" lean B2R.lean)
  rc=0
  audit_generated transfer "$work/noop" > "$work/logs/noop.json" || rc=$?
  test "$rc" = 1
  bun -e '
    const r = await Bun.file(process.argv[1]).json();
    if (r.ok !== false || !r.failures.some(f => f.kind === "function_mismatch"))
      throw Error(JSON.stringify(r.failures));
  ' "$work/logs/noop.json"
  pass_req "req_audit_noop" "Lean proved conservation; cross-check caught the missing transfer"
fi

run_required_positive \
  "req_permissions_lean_only" "$work/permissions_lean_only" 3 "" "" \
  --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
  --laws "$REPO_ROOT/examples/permissions/LAWS.bend" || true

# ---------------------------------------------------------------------------
# 2. Minimum Surface Control: Pure Nat/Bool/Pairs/ADTs/Matches/Applications + Hypotheses
# ---------------------------------------------------------------------------
run_required_positive \
  "req_hypotheses_proof" "$work/hypotheses_proof" 3 "" "" \
  --kernel "$FIXTURES/hypotheses/kernel.bend" \
  --laws "$FIXTURES/hypotheses/LAWS.bend" \
  --proof "$FIXTURES/hypotheses/PROOF.bend" || true

run_required_positive \
  "req_hypotheses_lean_only" "$work/hypotheses_lean_only" 3 "" "" \
  --kernel "$FIXTURES/hypotheses/kernel.bend" \
  --laws "$FIXTURES/hypotheses/LAWS.bend" || true

# Structural induction over the original lists and tree, with no Bend proof.
LISTS_SRC="$REPO_ROOT/examples/lists"
if run_required_positive "req_lists" "$work/lists" 13 "" "" \
  --kernel "$LISTS_SRC/kernel.bend" --laws "$LISTS_SRC/LAWS.bend" --json
then
  if verify_lean_receipt "$work/logs/req_lists_emit.out" publish 13 &&
     verify_lean_receipt "$work/logs/req_lists_check.out" check 13; then
    pass_req "req_lists_receipts" "13 theorems checked on both invocations"
  else
    fail_req "req_lists_receipts" "incorrect list verification receipt" "$LAST_OUT"
  fi
fi

# ---------------------------------------------------------------------------
# 3. False Controls: Missing sortedness premise, False Transfer & False Permissions
# ---------------------------------------------------------------------------
# Inserting 0 into [2, 1] leaves it out of order. Remove only the premise
# from the copied law and require rejection by Lean, not a frontend failure.
mkdir "$work/unsorted"
cp "$LISTS_SRC/kernel.bend" "$work/unsorted/"
sed '/^  for before: {K\.sorted(xs) == True{} : Bool}$/d' "$LISTS_SRC/LAWS.bend" > "$work/unsorted/LAWS.bend"
if cmp -s "$LISTS_SRC/LAWS.bend" "$work/unsorted/LAWS.bend"; then
  echo "ERROR: failed to remove the sortedness premise." >&2
  exit 2
fi
run_b2r "$B2R_TIMEOUT" "req_unsorted" --kernel "$work/unsorted/kernel.bend" \
  --laws "$work/unsorted/LAWS.bend" --out "$work/unsorted_out" --json
if [[ $LAST_RC -ne 1 || -e "$work/unsorted_out" ]] || ! bun -e '
  const r = await Bun.file(process.argv[1]).json();
  if (r.ok !== false || r.stage !== "lean_check" || r.ir?.laws !== 13 ||
      r.claims?.axiomsChecked !== false || !r.error.includes("law_insert_sorted"))
    throw Error("expected Lean to reject the changed insertion law");
' "$LAST_OUT"; then
  fail_req "req_unsorted" "did not reject the false insertion law in Lean" "$LAST_OUT"
else
  pass_req "req_unsorted" "Lean rejected insertion without a sorted input"
fi

FALSE_TRANSFER_DIR="$work/false_transfer_src"
mkdir -p "$FALSE_TRANSFER_DIR"
cp "$REPO_ROOT/examples/transfer/LAWS.bend" "$REPO_ROOT/examples/transfer/PROOF.bend" "$FALSE_TRANSFER_DIR/"
sed 's/Nat\.is_le(amount, payer)/True{}/' "$REPO_ROOT/examples/transfer/kernel.bend" > "$FALSE_TRANSFER_DIR/kernel.bend"
if cmp -s "$REPO_ROOT/examples/transfer/kernel.bend" "$FALSE_TRANSFER_DIR/kernel.bend"; then
  echo "ERROR: failed to create false transfer mutation." >&2
  exit 2
fi

run_b2r "$B2R_TIMEOUT" "req_false_transfer_with_proof" \
  --kernel "$FALSE_TRANSFER_DIR/kernel.bend" \
  --laws "$FALSE_TRANSFER_DIR/LAWS.bend" \
  --proof "$FALSE_TRANSFER_DIR/PROOF.bend" \
  --out "$work/out_false_transfer_proof"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_false_transfer_with_proof" "accepted false transfer (balance check removed) with --proof" "$LAST_OUT"
else
  pass_req "req_false_transfer_with_proof" "rejected exit=$LAST_RC"
fi

run_b2r "$B2R_TIMEOUT" "req_false_transfer_without_proof" \
  --kernel "$FALSE_TRANSFER_DIR/kernel.bend" \
  --laws "$FALSE_TRANSFER_DIR/LAWS.bend" \
  --out "$work/out_false_transfer_lean"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_false_transfer_without_proof" "SOUNDNESS BUG: accepted false transfer without --proof" "$LAST_OUT"
else
  pass_req "req_false_transfer_without_proof" "rejected by Lean exit=$LAST_RC"
fi

FALSE_PERM_DIR="$work/false_perm_src"
mkdir -p "$FALSE_PERM_DIR"
cp "$REPO_ROOT/examples/permissions/LAWS.bend" "$FALSE_PERM_DIR/"
sed '/case Pending{}:/ { n; s/Hold{}/PermitSend{}/; }' "$REPO_ROOT/examples/permissions/kernel.bend" > "$FALSE_PERM_DIR/kernel.bend"
if cmp -s "$REPO_ROOT/examples/permissions/kernel.bend" "$FALSE_PERM_DIR/kernel.bend"; then
  echo "ERROR: failed to create false permissions mutation." >&2
  exit 2
fi

run_b2r "$B2R_TIMEOUT" "req_false_permissions_without_proof" \
  --kernel "$FALSE_PERM_DIR/kernel.bend" \
  --laws "$FALSE_PERM_DIR/LAWS.bend" \
  --out "$work/out_false_perm_lean"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_false_permissions_without_proof" "SOUNDNESS BUG: accepted false permissions without --proof" "$LAST_OUT"
else
  pass_req "req_false_permissions_without_proof" "rejected by Lean exit=$LAST_RC"
fi

# ---------------------------------------------------------------------------
# 4. Deliberate Missing Proof Obligations (Bend incomplete/hole/unsafe, missing hyp, deleted theorem)
# ---------------------------------------------------------------------------
# Positive control: same kernel + laws succeed without --proof, proving the --proof
# failure below is specifically due to the missing proof obligation.
run_required_positive \
  "req_missing_proof_control_lean_only" "$work/missing_proof_control" 2 "" "" \
  --kernel "$FIXTURES/missing-proof/kernel.bend" \
  --laws "$FIXTURES/missing-proof/LAWS.bend" || true

run_b2r "$QUICK_TIMEOUT" "req_missing_bend_proof_obligation" \
  --kernel "$FIXTURES/missing-proof/kernel.bend" \
  --laws "$FIXTURES/missing-proof/LAWS.bend" \
  --proof "$FIXTURES/missing-proof/PROOF_incomplete.bend" \
  --out "$work/out_missing_proof_incomplete"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_missing_bend_proof_obligation" "accepted incomplete --proof missing second law" "$LAST_OUT"
else
  pass_req "req_missing_bend_proof_obligation" "rejected incomplete --proof exit=$LAST_RC"
fi

run_b2r "$QUICK_TIMEOUT" "req_bend_hole_in_proof" \
  --kernel "$FIXTURES/missing-proof/kernel.bend" \
  --laws "$FIXTURES/missing-proof/LAWS.bend" \
  --proof "$FIXTURES/missing-proof/PROOF_hole.bend" \
  --out "$work/out_missing_proof_hole"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_bend_hole_in_proof" "accepted --proof containing unresolved ?hole" "$LAST_OUT"
else
  pass_req "req_bend_hole_in_proof" "rejected ?hole proof exit=$LAST_RC"
fi

run_b2r "$QUICK_TIMEOUT" "req_unsafe_bend_proof" \
  --kernel "$FIXTURES/missing-proof/kernel.bend" \
  --laws "$FIXTURES/missing-proof/LAWS_false.bend" \
  --proof "$FIXTURES/missing-proof/PROOF_unsafe.bend" \
  --out "$work/out_missing_proof_unsafe"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_unsafe_bend_proof" "SOUNDNESS BUG: accepted @unsafe Bend proof of false law" "$LAST_OUT"
else
  pass_req "req_unsafe_bend_proof" "rejected @unsafe proof exit=$LAST_RC"
fi

run_b2r "$B2R_TIMEOUT" "req_missing_hypothesis_obligation" \
  --kernel "$FIXTURES/hypotheses/kernel.bend" \
  --laws "$FIXTURES/hypotheses/LAWS_missing_hyp.bend" \
  --out "$work/out_missing_hyp"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_missing_hypothesis_obligation" "SOUNDNESS BUG: accepted law missing required hypothesis" "$LAST_OUT"
else
  pass_req "req_missing_hypothesis_obligation" "rejected unprovable law exit=$LAST_RC"
fi

if [[ $PERM_OK -eq 1 ]]; then
  del_thm_dir="$work/perm_deleted_theorem"
  cp -R "$PERM_OUT" "$del_thm_dir"
  if ! del_thm_b2r=$(find_b2r_lean "$del_thm_dir"); then
    fail_req "req_missing_emitted_theorem_check" "missing B2R.lean in copied permissions output"
  elif ! delete_last_theorem "$del_thm_b2r" 2>"$work/logs/del_thm.err"; then
    fail_req "req_missing_emitted_theorem_check" "could not locate theorem declaration to delete in B2R.lean" "$work/logs/del_thm.err"
  else
    run_b2r "$QUICK_TIMEOUT" "req_missing_emitted_theorem_check" \
      --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
      --laws "$REPO_ROOT/examples/permissions/LAWS.bend" \
      --proof "$REPO_ROOT/examples/permissions/PROOF.bend" \
      --out "$del_thm_dir" --check
    if [[ $LAST_RC -eq 0 ]]; then
      fail_req "req_missing_emitted_theorem_check" "SOUNDNESS BUG: --check accepted B2R.lean with deleted theorem" "$LAST_OUT"
    else
      pass_req "req_missing_emitted_theorem_check" "rejected deleted theorem exit=$LAST_RC"
    fi
  fi
else
  fail_req "req_missing_emitted_theorem_check" "blocked: prerequisite req_permissions_proof failed"
fi

# ---------------------------------------------------------------------------
# 5. Altered Output, Never-Execute-Edited-File, Source Freshness, Symlinks, Nonempty-Dir
# ---------------------------------------------------------------------------
if [[ $TRANSFER_OK -eq 1 ]]; then
  # 5a. Never execute an edited B2R.lean under --check (compile-time #eval IO sentinel).
  noexec_dir="$work/tamper_noexec"
  cp -R "$TRANSFER_OUT" "$noexec_dir"
  noexec_b2r=$(find_b2r_lean "$noexec_dir")
  sentinel_b2r="$work/sentinel_b2r_executed"
  printf '\n#eval (_root_.IO.FS.writeFile (_root_.System.FilePath.mk "%s") "executed" : _root_.IO _root_.Unit)\n' \
    "$sentinel_b2r" >> "$noexec_b2r"
  run_b2r "$QUICK_TIMEOUT" "req_altered_b2r_no_exec" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$noexec_dir" --check
  if [[ -e "$sentinel_b2r" ]]; then
    fail_req "req_altered_b2r_no_exec" "SECURITY BUG: --check executed edited B2R.lean (sentinel created!)" "$LAST_ERR"
  elif [[ $LAST_RC -eq 0 ]]; then
    fail_req "req_altered_b2r_no_exec" "--check accepted edited B2R.lean" "$LAST_OUT"
  else
    pass_req "req_altered_b2r_no_exec" "rejected edited B2R.lean without executing it (exit=$LAST_RC)"
  fi

  # 5b. Trivial comment edit, injected axiom, and deleted B2R.lean under --check.
  alt_fail=""
  comment_dir="$work/tamper_comment"
  cp -R "$TRANSFER_OUT" "$comment_dir"
  printf '\n-- tampered byte\n' >> "$(find_b2r_lean "$comment_dir")"
  run_b2r "$QUICK_TIMEOUT" "req_altered_comment" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$comment_dir" --check
  [[ $LAST_RC -ne 0 ]] || alt_fail+="comment-edit-accepted "

  axiom_dir="$work/tamper_axiom"
  cp -R "$TRANSFER_OUT" "$axiom_dir"
  printf '\naxiom b2r_injected_tamper : False\n' >> "$(find_b2r_lean "$axiom_dir")"
  run_b2r "$QUICK_TIMEOUT" "req_altered_axiom" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$axiom_dir" --check
  [[ $LAST_RC -ne 0 ]] || alt_fail+="axiom-edit-accepted "

  missing_b2r_dir="$work/tamper_missing_b2r"
  cp -R "$TRANSFER_OUT" "$missing_b2r_dir"
  rm -f "$(find_b2r_lean "$missing_b2r_dir")"
  run_b2r "$QUICK_TIMEOUT" "req_altered_missing_b2r" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$missing_b2r_dir" --check
  [[ $LAST_RC -ne 0 ]] || alt_fail+="missing-B2R.lean-accepted "

  if [[ -n "$alt_fail" ]]; then
    fail_req "req_altered_b2r_variants" "failed subcases: $alt_fail"
  else
    pass_req "req_altered_b2r_variants" "rejected comment edit, axiom edit, and missing B2R.lean"
  fi

  # 5c. Tampered lakefile / lean-toolchain under --check (must refuse and never execute lakefile.lean).
  proj_fail=""
  if [[ -f "$TRANSFER_OUT/lakefile.lean" ]]; then
    lf_dir="$work/tamper_lakefile_lean"
    cp -R "$TRANSFER_OUT" "$lf_dir"
    sentinel_lf="$work/sentinel_lakefile_executed"
    printf '\n#eval (_root_.IO.FS.writeFile (_root_.System.FilePath.mk "%s") "executed" : _root_.IO _root_.Unit)\n' \
      "$sentinel_lf" >> "$lf_dir/lakefile.lean"
    run_b2r "$QUICK_TIMEOUT" "req_altered_lakefile_lean" \
      --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
      --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
      --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
      --out "$lf_dir" --check
    if [[ -e "$sentinel_lf" ]]; then
      proj_fail+="lakefile.lean-EXECUTED "
    elif [[ $LAST_RC -eq 0 ]]; then
      proj_fail+="lakefile.lean-edit-accepted "
    fi
  elif [[ -f "$TRANSFER_OUT/lakefile.toml" ]]; then
    lf_dir="$work/tamper_lakefile_toml"
    cp -R "$TRANSFER_OUT" "$lf_dir"
    printf '\n# tampered lakefile\n' >> "$lf_dir/lakefile.toml"
    run_b2r "$QUICK_TIMEOUT" "req_altered_lakefile_toml" \
      --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
      --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
      --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
      --out "$lf_dir" --check
    [[ $LAST_RC -ne 0 ]] || proj_fail+="lakefile.toml-edit-accepted "
  fi
  if [[ -f "$TRANSFER_OUT/lean-toolchain" ]]; then
    tc_dir="$work/tamper_toolchain"
    cp -R "$TRANSFER_OUT" "$tc_dir"
    printf 'leanprover/lean4:v4.0.0\n' > "$tc_dir/lean-toolchain"
    run_b2r "$QUICK_TIMEOUT" "req_altered_toolchain" \
      --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
      --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
      --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
      --out "$tc_dir" --check
    [[ $LAST_RC -ne 0 ]] || proj_fail+="lean-toolchain-edit-accepted "
  fi
  if [[ -n "$proj_fail" ]]; then
    fail_req "req_altered_project_files_check" "failed subcases: $proj_fail"
  else
    pass_req "req_altered_project_files_check" "rejected altered project metadata without execution"
  fi
else
  fail_req "req_altered_b2r_no_exec" "blocked: prerequisite req_transfer_proof failed"
  fail_req "req_altered_b2r_variants" "blocked: prerequisite req_transfer_proof failed"
  fail_req "req_altered_project_files_check" "blocked: prerequisite req_transfer_proof failed"
fi

# 5d. Source freshness: modifying kernel.bend, LAWS.bend, or breaking PROOF.bend after emission.
FRESH_SRC="$work/fresh_src"
FRESH_OUT="$work/fresh_out"
mkdir -p "$FRESH_SRC"
cp "$REPO_ROOT/examples/transfer/"{kernel,LAWS,PROOF}.bend "$FRESH_SRC/"
run_b2r "$B2R_TIMEOUT" "req_fresh_init" \
  --kernel "$FRESH_SRC/kernel.bend" \
  --laws "$FRESH_SRC/LAWS.bend" \
  --proof "$FRESH_SRC/PROOF.bend" \
  --out "$FRESH_OUT"
if [[ $LAST_RC -ne 0 ]]; then
  fail_req "req_source_freshness" "failed to generate baseline fresh output (exit $LAST_RC)" "$LAST_ERR"
else
  fresh_fail=""
  # Mutate kernel.bend (valid additional helper; still passes Bend + PROOF).
  printf '\ndef extra_helper(x: Nat) -> Nat:\n  Nat.add(x, 1n)\n' >> "$FRESH_SRC/kernel.bend"
  run_b2r "$B2R_TIMEOUT" "req_fresh_kernel_changed" \
    --kernel "$FRESH_SRC/kernel.bend" \
    --laws "$FRESH_SRC/LAWS.bend" \
    --proof "$FRESH_SRC/PROOF.bend" \
    --out "$FRESH_OUT" --check
  [[ $LAST_RC -ne 0 ]] || fresh_fail+="changed-kernel-accepted "

  # Restore kernel.bend, add a second valid law to LAWS.bend.
  cp "$REPO_ROOT/examples/transfer/kernel.bend" "$FRESH_SRC/kernel.bend"
  printf '\nlaw zero_sum:\n  {K.sum((0n, 0n)) == 0n : Nat}\n' >> "$FRESH_SRC/LAWS.bend"
  run_b2r "$B2R_TIMEOUT" "req_fresh_laws_changed" \
    --kernel "$FRESH_SRC/kernel.bend" \
    --laws "$FRESH_SRC/LAWS.bend" \
    --out "$FRESH_OUT" --check
  [[ $LAST_RC -ne 0 ]] || fresh_fail+="changed-laws-accepted "

  # Restore LAWS.bend, break PROOF.bend (remove the proof definition).
  cp "$REPO_ROOT/examples/transfer/LAWS.bend" "$FRESH_SRC/LAWS.bend"
  printf 'import Base\nimport ./kernel.bend as K\nimport ./LAWS.bend as L\n' > "$FRESH_SRC/PROOF.bend"
  run_b2r "$QUICK_TIMEOUT" "req_fresh_proof_broken" \
    --kernel "$FRESH_SRC/kernel.bend" \
    --laws "$FRESH_SRC/LAWS.bend" \
    --proof "$FRESH_SRC/PROOF.bend" \
    --out "$FRESH_OUT" --check
  [[ $LAST_RC -ne 0 ]] || fresh_fail+="broken-proof-accepted "

  if [[ -n "$fresh_fail" ]]; then
    fail_req "req_source_freshness" "failed subcases: $fresh_fail"
  else
    pass_req "req_source_freshness" "rejected stale output on modified kernel, modified laws, and broken proof"
  fi
fi

# 5e. Symlink refusals (fresh emit and --check).
sym_fail=""
sym_target="$work/sym_target_empty"
mkdir -p "$sym_target"
ln -s "$sym_target" "$work/out_sym_dir"
run_b2r "$QUICK_TIMEOUT" "req_sym_out_dir" \
  --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
  --out "$work/out_sym_dir"
if [[ $LAST_RC -eq 0 ]]; then
  sym_fail+="symlink-out-dir-accepted "
elif [[ -n "$(ls -A "$sym_target")" ]]; then
  sym_fail+="symlink-target-modified "
fi

ln -s "$work/sym_dangling_target" "$work/out_sym_dangling"
run_b2r "$QUICK_TIMEOUT" "req_sym_out_dangling" \
  --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
  --out "$work/out_sym_dangling"
if [[ $LAST_RC -eq 0 ]]; then
  sym_fail+="dangling-symlink-out-accepted "
elif [[ -e "$work/sym_dangling_target" ]]; then
  sym_fail+="dangling-symlink-target-created "
fi

if [[ $TRANSFER_OK -eq 1 ]]; then
  sym_check_dir="$work/sym_check_b2r"
  cp -R "$TRANSFER_OUT" "$sym_check_dir"
  sym_b2r_path=$(find_b2r_lean "$sym_check_dir")
  mv "$sym_b2r_path" "$work/outside_B2R.lean"
  ln -s "$work/outside_B2R.lean" "$sym_b2r_path"
  run_b2r "$QUICK_TIMEOUT" "req_sym_check_b2r" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$sym_check_dir" --check
  [[ $LAST_RC -ne 0 ]] || sym_fail+="symlink-B2R.lean-check-accepted "

  ln -s "$TRANSFER_OUT" "$work/sym_check_root"
  run_b2r "$QUICK_TIMEOUT" "req_sym_check_root" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$work/sym_check_root" --check
  [[ $LAST_RC -ne 0 ]] || sym_fail+="symlink-root-check-accepted "
else
  sym_fail+="blocked-by-transfer_proof "
fi

if [[ -n "$sym_fail" ]]; then
  fail_req "req_symlink_refusals" "failed subcases: $sym_fail"
else
  pass_req "req_symlink_refusals" "refused symlink --out (dir & dangling) and symlink --check targets"
fi

# 5f. Nonempty-dir and non-directory --out refusals (must preserve existing content).
ne_fail=""
ne_file_dir="$work/nonempty_regular"
mkdir -p "$ne_file_dir"
printf 'keep-me-intact\n' > "$ne_file_dir/keep.txt"
run_b2r "$QUICK_TIMEOUT" "req_ne_regular" \
  --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
  --out "$ne_file_dir"
if [[ $LAST_RC -eq 0 ]]; then
  ne_fail+="nonempty-regular-accepted "
elif [[ "$(cat "$ne_file_dir/keep.txt")" != "keep-me-intact" ]]; then
  ne_fail+="nonempty-regular-clobbered "
fi

ne_dot_dir="$work/nonempty_hidden"
mkdir -p "$ne_dot_dir"
printf 'hidden-sentinel\n' > "$ne_dot_dir/.keep"
run_b2r "$QUICK_TIMEOUT" "req_ne_hidden" \
  --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
  --out "$ne_dot_dir"
if [[ $LAST_RC -eq 0 ]]; then
  ne_fail+="nonempty-hidden-accepted "
elif [[ "$(cat "$ne_dot_dir/.keep")" != "hidden-sentinel" ]]; then
  ne_fail+="nonempty-hidden-clobbered "
fi

ne_plain_file="$work/out_is_regular_file"
printf 'do-not-overwrite\n' > "$ne_plain_file"
run_b2r "$QUICK_TIMEOUT" "req_ne_plain_file" \
  --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
  --out "$ne_plain_file"
if [[ $LAST_RC -eq 0 ]]; then
  ne_fail+="regular-file-out-accepted "
elif [[ "$(cat "$ne_plain_file")" != "do-not-overwrite" ]]; then
  ne_fail+="regular-file-out-clobbered "
fi

if [[ $PERM_OK -eq 1 ]]; then
  perm_b2r_before=$(cat "$(find_b2r_lean "$PERM_OUT")")
  run_b2r "$QUICK_TIMEOUT" "req_ne_prior_out" \
    --kernel "$REPO_ROOT/examples/permissions/kernel.bend" \
    --laws "$REPO_ROOT/examples/permissions/LAWS.bend" \
    --proof "$REPO_ROOT/examples/permissions/PROOF.bend" \
    --out "$PERM_OUT"
  if [[ $LAST_RC -eq 0 ]]; then
    ne_fail+="reemit-into-existing-out-accepted "
  elif [[ "$(cat "$(find_b2r_lean "$PERM_OUT")")" != "$perm_b2r_before" ]]; then
    ne_fail+="existing-out-clobbered "
  fi
else
  ne_fail+="blocked-by-permissions_proof "
fi

if [[ -n "$ne_fail" ]]; then
  fail_req "req_nonempty_dir_refusals" "failed subcases: $ne_fail"
else
  pass_req "req_nonempty_dir_refusals" "refused regular file, hidden file, plain-file --out, and prior output dir"
fi

# ---------------------------------------------------------------------------
# 6. Hostile Names (Lean keywords, namespace/prelude collisions, A.b vs A_b, spaces in path)
# ---------------------------------------------------------------------------
mkdir -p "$work/dir with spaces"
run_required_positive \
  "req_hostile_names_proof" "$work/dir with spaces/hostile proof" 6 "" "" \
  --kernel "$FIXTURES/hostile-names/kernel.bend" \
  --laws "$FIXTURES/hostile-names/LAWS.bend" \
  --proof "$FIXTURES/hostile-names/PROOF.bend" || true

run_required_positive \
  "req_hostile_names_lean_only" "$work/dir with spaces/hostile lean" 6 "" "" \
  --kernel "$FIXTURES/hostile-names/kernel.bend" \
  --laws "$FIXTURES/hostile-names/LAWS.bend" || true

# ---------------------------------------------------------------------------
# 7. Stale `.olean` Defenses
# ---------------------------------------------------------------------------
if [[ $TRANSFER_OK -eq 1 && $PERM_OK -eq 1 && -n "$TRANSFER_OLEAN" && -n "$PERM_OLEAN" ]]; then
  # 7a. Pre-existing stale B2R.olean in fresh --out (both root and .lake/build/...).
  stale_fresh_fail=""
  stale_root="$work/stale_olean_root"
  mkdir -p "$stale_root"
  cp "$TRANSFER_OLEAN" "$stale_root/B2R.olean"
  run_b2r "$QUICK_TIMEOUT" "req_stale_olean_root" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$stale_root"
  [[ $LAST_RC -ne 0 ]] || stale_fresh_fail+="root-olean-accepted "

  stale_lake="$work/stale_olean_lake"
  mkdir -p "$stale_lake/.lake/build/lib/lean"
  cp "$TRANSFER_OLEAN" "$stale_lake/.lake/build/lib/lean/B2R.olean"
  run_b2r "$QUICK_TIMEOUT" "req_stale_olean_lake" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$stale_lake"
  [[ $LAST_RC -ne 0 ]] || stale_fresh_fail+="dot-lake-olean-accepted "

  if [[ -n "$stale_fresh_fail" ]]; then
    fail_req "req_stale_olean_fresh_dir" "failed subcases: $stale_fresh_fail"
  else
    pass_req "req_stale_olean_fresh_dir" "refused fresh emit into dirs pre-seeded with stale B2R.olean"
  fi

  # 7b. Future-dated valid .olean must not mask false source, tampered B2R.lean,
  #     or missing Lean under --check; poisoned LEAN_PATH must not hijack results.
  stale_check_fail=""

  stale_false_dir="$work/stale_check_false_src"
  cp -R "$TRANSFER_LAKE" "$stale_false_dir"
  while IFS= read -r art; do
    [[ -n "$art" ]] && touch_future "$art"
  done < <(find "$stale_false_dir/.lake" -type f \( -name '*.olean' -o -name '*.trace' -o -name '*.ilean' \))
  run_b2r "$B2R_TIMEOUT" "req_stale_olean_false_src" \
    --kernel "$FALSE_TRANSFER_DIR/kernel.bend" \
    --laws "$FALSE_TRANSFER_DIR/LAWS.bend" \
    --out "$stale_false_dir" --check
  [[ $LAST_RC -ne 0 ]] || stale_check_fail+="future-olean-masked-false-source "

  stale_tamper_dir="$work/stale_check_tamper_b2r"
  cp -R "$TRANSFER_LAKE" "$stale_tamper_dir"
  printf '\n-- tampered under future olean\n' >> "$(find_b2r_lean "$stale_tamper_dir")"
  while IFS= read -r art; do
    [[ -n "$art" ]] && touch_future "$art"
  done < <(find "$stale_tamper_dir/.lake" -type f \( -name '*.olean' -o -name '*.trace' -o -name '*.ilean' \))
  run_b2r "$QUICK_TIMEOUT" "req_stale_olean_tamper_b2r" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$stale_tamper_dir" --check
  [[ $LAST_RC -ne 0 ]] || stale_check_fail+="future-olean-masked-tampered-B2R "

  # Both clean TRANSFER_OUT and pre-built TRANSFER_LAKE must fail --check when lean/lake are absent.
  run_b2r_no_lean "$QUICK_TIMEOUT" "req_check_clean_no_lean" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$TRANSFER_OUT" --check
  [[ $LAST_RC -ne 0 ]] || stale_check_fail+="check-clean-passed-without-lean "

  run_b2r_no_lean "$QUICK_TIMEOUT" "req_check_prebuilt_no_lean" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$TRANSFER_LAKE" --check
  [[ $LAST_RC -ne 0 ]] || stale_check_fail+="check-prebuilt-olean-passed-without-lean "

  # Poisoned LEAN_PATH with valid transfer B2R.olean must NOT let false transfer pass.
  poison_valid="$work/lean_path_valid_transfer"
  mkdir -p "$poison_valid"
  cp "$TRANSFER_OLEAN" "$poison_valid/B2R.olean"
  run_b2r_with_lean_path "$B2R_TIMEOUT" "req_lean_path_false_transfer" "$poison_valid" \
    --kernel "$FALSE_TRANSFER_DIR/kernel.bend" \
    --laws "$FALSE_TRANSFER_DIR/LAWS.bend" \
    --out "$work/out_lean_path_false"
  [[ $LAST_RC -ne 0 ]] || stale_check_fail+="LEAN_PATH-valid-olean-masked-false-transfer "

  # Poisoned LEAN_PATH with permissions B2R.olean (and another with corrupt bytes)
  # must NOT break valid transfer build.
  poison_perm="$work/lean_path_perm"
  mkdir -p "$poison_perm"
  cp "$PERM_OLEAN" "$poison_perm/B2R.olean"
  run_b2r_with_lean_path "$B2R_TIMEOUT" "req_lean_path_valid_transfer" "$poison_perm" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$work/out_lean_path_valid"
  if [[ $LAST_RC -ne 0 ]]; then
    stale_check_fail+="LEAN_PATH-mismatched-olean-broke-valid-transfer "
  elif ! verify_lean_project_static "$work/out_lean_path_valid" 1 "$work/logs/req_lean_path_valid_static.err"; then
    stale_check_fail+="LEAN_PATH-valid-transfer-failed-static "
  fi

  poison_corrupt="$work/lean_path_corrupt"
  mkdir -p "$poison_corrupt"
  printf 'NOT_A_VALID_LEAN_OLEAN_HEADER_CORRUPT_BYTES\n' > "$poison_corrupt/B2R.olean"
  run_b2r_with_lean_path "$B2R_TIMEOUT" "req_lean_path_corrupt_valid_transfer" "$poison_corrupt" \
    --kernel "$REPO_ROOT/examples/transfer/kernel.bend" \
    --laws "$REPO_ROOT/examples/transfer/LAWS.bend" \
    --proof "$REPO_ROOT/examples/transfer/PROOF.bend" \
    --out "$work/out_lean_path_corrupt_valid"
  if [[ $LAST_RC -ne 0 ]]; then
    stale_check_fail+="LEAN_PATH-corrupt-olean-broke-valid-transfer "
  elif ! verify_lean_project_static "$work/out_lean_path_corrupt_valid" 1 "$work/logs/req_lean_path_corrupt_valid_static.err"; then
    stale_check_fail+="LEAN_PATH-corrupt-valid-transfer-failed-static "
  fi

  if [[ -n "$stale_check_fail" ]]; then
    fail_req "req_stale_olean_defenses" "failed subcases: $stale_check_fail"
  else
    pass_req "req_stale_olean_defenses" "stale .olean / LEAN_PATH cannot mask failures or bypass Lean recheck"
  fi
else
  fail_req "req_stale_olean_fresh_dir" "blocked: prerequisite transfer/permissions lake build failed"
  fail_req "req_stale_olean_defenses" "blocked: prerequisite transfer/permissions lake build failed"
fi

# ---------------------------------------------------------------------------
# 8. Bad Flags, Duplicate Options, & User Proof Injection Refusal
# ---------------------------------------------------------------------------
T_K="$REPO_ROOT/examples/transfer/kernel.bend"
T_L="$REPO_ROOT/examples/transfer/LAWS.bend"
T_P="$REPO_ROOT/examples/transfer/PROOF.bend"
P_K="$REPO_ROOT/examples/permissions/kernel.bend"

bad_flag_failures=""
expect_bad_cli() {
  local label=$1
  local guard_out=$2
  shift 2
  run_b2r "$QUICK_TIMEOUT" "badcli_${label}" "$@"
  if [[ $LAST_RC -eq 0 ]]; then
    bad_flag_failures+="${label}(exit=0) "
    return
  fi
  if [[ -n "$guard_out" && -e "$guard_out" ]]; then
    bad_flag_failures+="${label}(created-out) "
  fi
}

expect_bad_cli "no_args" ""
expect_bad_cli "missing_kernel" "$work/bad_no_k" --out "$work/bad_no_k"
expect_bad_cli "missing_out" "" --kernel "$T_K"
expect_bad_cli "dup_kernel" "$work/bad_dup_k" --kernel "$T_K" --kernel "$P_K" --out "$work/bad_dup_k"
expect_bad_cli "dup_laws" "$work/bad_dup_l" --kernel "$T_K" --laws "$T_L" --laws "$T_L" --out "$work/bad_dup_l"
expect_bad_cli "dup_proof" "$work/bad_dup_p" --kernel "$T_K" --laws "$T_L" --proof "$T_P" --proof "$T_P" --out "$work/bad_dup_p"
expect_bad_cli "dup_out" "$work/bad_dup_o1" --kernel "$T_K" --out "$work/bad_dup_o1" --out "$work/bad_dup_o2"
expect_bad_cli "dup_check" "$work/bad_dup_c" --kernel "$T_K" --out "$work/bad_dup_c" --check --check
expect_bad_cli "dup_json" "$work/bad_dup_j" --kernel "$T_K" --out "$work/bad_dup_j" --json --json
expect_bad_cli "missing_kernel_val" "$work/bad_val_k" --kernel --out "$work/bad_val_k"
expect_bad_cli "missing_out_val" "" --kernel "$T_K" --out
expect_bad_cli "missing_laws_val" "$work/bad_val_l" --kernel "$T_K" --laws --out "$work/bad_val_l"
expect_bad_cli "missing_proof_val" "$work/bad_val_p" --kernel "$T_K" --laws "$T_L" --proof --out "$work/bad_val_p"
expect_bad_cli "unknown_flag" "$work/bad_unk" --kernel "$T_K" --out "$work/bad_unk" --bogus-flag
expect_bad_cli "unexpected_positional" "$work/bad_pos" extra.bend --kernel "$T_K" --out "$work/bad_pos"
expect_bad_cli "proof_without_laws" "$work/bad_pwl" --kernel "$T_K" --proof "$T_P" --out "$work/bad_pwl"
expect_bad_cli "lean_proof_injection" "$work/bad_inj" --kernel "$T_K" --laws "$T_L" --proof "$FIXTURES/unsupported/injected_proof.lean" --out "$work/bad_inj"
expect_bad_cli "same_kernel_and_laws" "$work/bad_same" --kernel "$T_K" --laws "$T_K" --out "$work/bad_same"
expect_bad_cli "nonexistent_kernel" "$work/bad_nok" --kernel "$work/does_not_exist.bend" --out "$work/bad_nok"
expect_bad_cli "nonexistent_laws" "$work/bad_nol" --kernel "$T_K" --laws "$work/does_not_exist.bend" --out "$work/bad_nol"
expect_bad_cli "nonexistent_proof" "$work/bad_nop" --kernel "$T_K" --laws "$T_L" --proof "$work/does_not_exist.bend" --out "$work/bad_nop"

if [[ -n "$bad_flag_failures" ]]; then
  fail_req "req_bad_flags_and_duplicates" "failed subcases: $bad_flag_failures"
else
  pass_req "req_bad_flags_and_duplicates" "all 21 invalid-CLI / duplicate / injection cases rejected cleanly"
fi

# ---------------------------------------------------------------------------
# 9. Missing Lean Executable
# ---------------------------------------------------------------------------
no_lean_out="$work/out_missing_lean"
run_b2r_no_lean "$QUICK_TIMEOUT" "req_missing_lean_executable" \
  --kernel "$T_K" --laws "$T_L" --proof "$T_P" --out "$no_lean_out"
if [[ $LAST_RC -eq 0 ]]; then
  fail_req "req_missing_lean_executable" "SOUNDNESS BUG: succeeded without a Lean executable!" "$LAST_OUT"
elif [[ ! -s "$LAST_ERR" && ! -s "$LAST_OUT" ]]; then
  fail_req "req_missing_lean_executable" "exited $LAST_RC with no diagnostic output"
elif grep -qi "Bend .* compiler is not installed" "$LAST_ERR" "$LAST_OUT" 2>/dev/null; then
  fail_req "req_missing_lean_executable" "failed due to missing Bend cache instead of missing Lean" "$LAST_ERR"
else
  pass_req "req_missing_lean_executable" "failed cleanly without Lean (exit=$LAST_RC)"
fi

# ---------------------------------------------------------------------------
# 10. Out-of-Scope / Unsupported IR Refusal
# ---------------------------------------------------------------------------
unsup_fail=""
for probe in unsafe_loop hole_kernel io_kernel f32_kernel; do
  out_p="$work/out_unsup_${probe}"
  run_b2r "$QUICK_TIMEOUT" "req_unsup_${probe}" \
    --kernel "$FIXTURES/unsupported/${probe}.bend" \
    --out "$out_p"
  if [[ $LAST_RC -eq 0 ]]; then
    unsup_fail+="${probe}(exit=0) "
  elif [[ ! -s "$LAST_ERR" && ! -s "$LAST_OUT" ]]; then
    unsup_fail+="${probe}(silent-fail) "
  fi
done
if [[ -n "$unsup_fail" ]]; then
  fail_req "req_reject_unsupported_ir" "failed subcases: $unsup_fail"
else
  pass_req "req_reject_unsupported_ir" "rejected unsafe_loop, hole_kernel, io_kernel, and f32_kernel clearly"
fi

# ===========================================================================
# EXPLORATORY CASES (Beyond Minimum Surface; Soundness Still Strictly Enforced)
# ===========================================================================
if [[ $REQUIRED_ONLY -eq 0 ]]; then
  echo
  echo "=== EXPLORATORY CASES ==="

  run_exploratory_feature "examples_laws" 5 \
    --kernel "$REPO_ROOT/examples/laws/kernel.bend" \
    --laws "$REPO_ROOT/examples/laws/LAWS.bend"

  run_exploratory_feature "examples_checkin" 8 \
    --kernel "$REPO_ROOT/examples/checkin/kernel.bend" \
    --laws "$REPO_ROOT/examples/checkin/LAWS.bend" \
    --proof "$REPO_ROOT/examples/checkin/PROOF.bend"

  run_exploratory_feature "nat_rec_proof" 1 \
    --kernel "$FIXTURES/exploratory/nat_rec/kernel.bend" \
    --laws "$FIXTURES/exploratory/nat_rec/LAWS.bend" \
    --proof "$FIXTURES/exploratory/nat_rec/PROOF.bend"

  run_exploratory_feature "nat_rec_lean_only" 1 \
    --kernel "$FIXTURES/exploratory/nat_rec/kernel.bend" \
    --laws "$FIXTURES/exploratory/nat_rec/LAWS.bend"

  run_exploratory_feature "nested_adt" 2 \
    --kernel "$FIXTURES/exploratory/nested_adt/kernel.bend" \
    --laws "$FIXTURES/exploratory/nested_adt/LAWS.bend"

  run_exploratory_feature "maybe_string" 2 \
    --kernel "$FIXTURES/exploratory/maybe_string/kernel.bend" \
    --laws "$FIXTURES/exploratory/maybe_string/LAWS.bend"

  run_exploratory_feature "u32_arith" 1 \
    --kernel "$FIXTURES/exploratory/u32_arith/kernel.bend" \
    --laws "$FIXTURES/exploratory/u32_arith/LAWS.bend"

  run_exploratory_feature "hostile_recursors" 2 \
    --kernel "$FIXTURES/exploratory/hostile_recursors/kernel.bend" \
    --laws "$FIXTURES/exploratory/hostile_recursors/LAWS.bend" \
    --proof "$FIXTURES/exploratory/hostile_recursors/PROOF.bend"

  # Exploratory directory/build-cache policy probes (valid semantics either way,
  # recorded clearly for integration visibility):
  if [[ $TRANSFER_OK -eq 1 && -n "$TRANSFER_LAKE" ]]; then
    run_b2r "$B2R_TIMEOUT" "exp_check_after_clean_lake_build" \
      --kernel "$T_K" --laws "$T_L" --proof "$T_P" \
      --out "$TRANSFER_LAKE" --check
    if [[ $LAST_RC -eq 0 ]]; then
      exp_supported "check_after_clean_lake_build" "--check allows clean .lake/ artifacts and rechecks"
    else
      exp_rejected "check_after_clean_lake_build" "--check rejects .lake/ directory inside --out (exit=$LAST_RC)"
    fi

    if [[ $PERM_OK -eq 1 && -n "$PERM_OLEAN" ]]; then
      corrupt_lake="$work/exp_corrupt_dot_lake_olean"
      cp -R "$TRANSFER_LAKE" "$corrupt_lake"
      while IFS= read -r ol; do
        [[ -n "$ol" ]] && cp "$PERM_OLEAN" "$ol" && touch_future "$ol"
      done < <(find "$corrupt_lake/.lake" -name 'B2R.olean' -type f)
      while IFS= read -r tr; do
        [[ -n "$tr" ]] && touch_future "$tr"
      done < <(find "$corrupt_lake/.lake" -name '*.trace' -type f)
      run_b2r "$B2R_TIMEOUT" "exp_corrupt_dot_lake_olean" \
        --kernel "$T_K" --laws "$T_L" --proof "$T_P" \
        --out "$corrupt_lake" --check
      if [[ $LAST_RC -eq 0 ]]; then
        exp_supported "corrupt_dot_lake_olean" "--check isolated from .lake/ (re-verified B2R.lean cleanly)"
      else
        exp_rejected "corrupt_dot_lake_olean" "--check refused mismatched .lake B2R.olean (exit=$LAST_RC)"
      fi

      garbage_lake="$work/exp_garbage_dot_lake_olean"
      cp -R "$TRANSFER_LAKE" "$garbage_lake"
      while IFS= read -r ol; do
        [[ -n "$ol" ]] && printf 'CORRUPTED_OLEAN_PAYLOAD\n' > "$ol" && touch_future "$ol"
      done < <(find "$garbage_lake/.lake" -name 'B2R.olean' -type f)
      while IFS= read -r tr; do
        [[ -n "$tr" ]] && touch_future "$tr"
      done < <(find "$garbage_lake/.lake" -name '*.trace' -type f)
      run_b2r "$B2R_TIMEOUT" "exp_garbage_dot_lake_olean" \
        --kernel "$T_K" --laws "$T_L" --proof "$T_P" \
        --out "$garbage_lake" --check
      if [[ $LAST_RC -eq 0 ]]; then
        exp_supported "garbage_dot_lake_olean" "--check isolated from corrupted .lake B2R.olean"
      else
        exp_rejected "garbage_dot_lake_olean" "--check refused corrupted .lake B2R.olean (exit=$LAST_RC)"
      fi
    fi
  fi

  empty_dir_out="$work/exp_existing_empty_dir"
  mkdir -p "$empty_dir_out"
  run_b2r "$B2R_TIMEOUT" "exp_existing_empty_dir" \
    --kernel "$P_K" --out "$empty_dir_out"
  if [[ $LAST_RC -eq 0 ]]; then
    if verify_lean_project_static "$empty_dir_out" 0 "$work/logs/exp_empty_dir_static.err"; then
      exp_supported "existing_empty_dir_out" "allows pre-created empty directory as --out"
    else
      exp_unsound "existing_empty_dir_out" "accepted empty dir but output failed static check" "$work/logs/exp_empty_dir_static.err"
    fi
  else
    exp_rejected "existing_empty_dir_out" "strictly requires non-existent --out path (exit=$LAST_RC)"
  fi
fi

# ===========================================================================
# Summary & Final Verdict
# ===========================================================================
echo
echo "=== SUMMARY ==="
printf 'Required:    PASS=%d FAIL=%d\n' "$REQ_PASS" "$REQ_FAIL"
if [[ $REQUIRED_ONLY -eq 0 ]]; then
  printf 'Exploratory: SUPPORTED=%d REJECTED=%d UNSOUND=%d\n' \
    "$EXP_SUPPORTED" "$EXP_REJECTED" "$EXP_UNSOUND"
fi

if [[ ${#REQ_FAILURES[@]} -gt 0 ]]; then
  echo "Required failures:"
  for item in "${REQ_FAILURES[@]}"; do
    printf '  - %s\n' "$item"
  done
fi
if [[ ${#EXP_UNSOUND_LIST[@]} -gt 0 ]]; then
  echo "Exploratory SOUNDNESS failures:"
  for item in "${EXP_UNSOUND_LIST[@]}"; do
    printf '  - %s\n' "$item"
  done
fi

if [[ $REQ_FAIL -gt 0 || $EXP_UNSOUND -gt 0 ]]; then
  exit 1
fi
if [[ $STRICT_EXPLORATORY -eq 1 && $EXP_REJECTED -gt 0 ]]; then
  echo "Strict exploratory mode enabled and $EXP_REJECTED exploratory probe(s) were rejected." >&2
  exit 1
fi
echo "ACCEPTANCE PASS"
exit 0
