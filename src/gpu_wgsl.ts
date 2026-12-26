// The part of a kernel that is the same for every kernel: the buffers, the queue of
// tasks, the join nodes and the errors.
import { ARRAYS, HEAP, NODES } from "./gpu_arrays.ts";
import type { Entry } from "./gpu_segments.ts";
import { ELEMENTARY, FLOAT_FIX, FLOATS, NAT_DIVMOD, OPERATIONS } from "./gpu_prims.ts";

/** The words of a join node before the stack that it keeps. */
export const HDR = 10;
/** The words of a task before its arguments. */
export const TASK_HEAD = 6;
/**
 * The stack of a lane, in words. A frame beyond it is the error STACK. A GPU compiler clears it
 * word by word in each lane: 4096 words took SwiftShader 2.6 s to compile, and these take 0.9 s.
 */
export const STACK = 1024;

export interface Shader {
  readonly fn: string;
  readonly heap: boolean;
  readonly loops: boolean;
  readonly arrays: boolean;
  readonly nodes: boolean;
  readonly approximate: boolean;
  readonly elementary: boolean;
  readonly natDiv: boolean;
  readonly task: number;
  readonly node: number;
  /** The widest answer of a function of segments. */
  readonly ret: number;
  readonly frames: ReadonlyMap<string, number>;
  readonly entries: readonly Entry[];
  readonly segments: ReadonlyMap<number, readonly string[]>;
  readonly functions: readonly string[];
}

const BUFFERS = `struct Params { want: u32, taskCap: u32, nodeCap: u32, heapCap: u32, stepCap: u32, slice: u32, stopYield: u32, work: u32, zero0: u32, zero1: u32, zero2: u32, zero3: u32 }
@group(0) @binding(0) var<uniform> P: Params;
@group(0) @binding(1) var<storage, read_write> ctl: array<atomic<u32>, 32>;
@group(0) @binding(2) var<storage, read> tin: array<u32>;
@group(0) @binding(3) var<storage, read_write> tout: array<u32>;
@group(0) @binding(4) var<storage, read> ain: array<u32, 4>;
@group(0) @binding(5) var<storage, read_write> aout: array<atomic<u32>, 4>;
@group(0) @binding(6) var<storage, read_write> nodes: array<atomic<u32>>;`;

// A lane has the stack S of its task, the answer of the last call in ret, and the
// task's own words: where its answer goes, and who it is for the race check.
const state = (loops: boolean) => `var<private> S: array<u32, STACK>;
var<private> pc: u32;
var<private> fp: u32;
var<private> sp: u32;
var<private> steps: u32;
var<private> limit: u32;
var<private> stop_at: u32;${loops ? "\nvar<private> cap_at: u32;\nvar<private> ran_loop: bool;" : ""}
var<private> dead: bool;
var<private> returning: bool;
var<private> forking: bool;
var<private> ip_disp: bool;
var<private> in_place: bool;
var<private> my_lane: u32;
var<private> cur: u32;
var<private> y_node: u32;
var<private> y_cap: u32;
var<private> kid_gen: u32;
var<private> t_parent: u32;
var<private> t_slot: u32;
var<private> t_id: u32;
var<private> t_gen: u32;
var<private> t_solo: u32;
var<private> t_width: u32;

// The first error stays. The weak exchange may fail for no reason, so ask again.
fn fail(code: u32) {
  dead = true;
  loop {
    let r = atomicCompareExchangeWeak(&ctl[0], 0u, code);
    if (r.exchanged || r.old_value != 0u) { break; }
  }
}

fn tick() -> bool {
  steps += 1u;
  if (steps > P.stepCap) { fail(8u); }
  if ((steps & 1023u) == 0u && atomicLoad(&ctl[0]) != 0u) { dead = true; }
  return dead;
}
${loops ? `
fn loop_tick() -> bool {
  steps += 1u;
  if (steps >= stop_at) {
    if (steps > P.stepCap) { fail(8u); }
    return true;
  }
  return false;
}
` : ""}
fn push(fid: u32, parent: u32, slot: u32, id: u32, gen: u32, solo: u32) -> u32 {
  let i = atomicAdd(&aout[3], 1u);
  if (i >= P.taskCap) { fail(4u); return 0u; }
  _ = atomicMax(&aout[0], i / 64u + 1u);
  let at = i * TASK;
  tout[at] = fid;
  tout[at + 1u] = parent;
  tout[at + 2u] = slot;
  tout[at + 3u] = id;
  tout[at + 4u] = gen;
  tout[at + 5u] = solo;
  return at;
}

fn push_node(fid: u32, node: u32) {
  var i: u32;
  if (ip_disp) {
    i = P.want + atomicAdd(&ctl[8], 1u);
    if (i >= P.taskCap) { fail(4u); return; }
    _ = atomicMax(&aout[3], i + 1u);
    _ = atomicAdd(&ctl[11], 1u);
  } else {
    i = atomicAdd(&aout[3], 1u);
    if (i >= P.taskCap) { fail(4u); return; }
  }
  _ = atomicMax(&aout[0], i / 64u + 1u);
  let at = i * TASK;
  tout[at] = fid;
  tout[at + 6u] = node;
}

fn leave() {
  let frame = fp;
  pc = S[frame];
  fp = S[frame + 1u];
  sp = frame;
  returning = true;
}

// A task ends: its answer goes to its place in the node of its parent, and the last
// of the tasks of a fork starts what comes after it. Node 0 has the answer of the call.
fn finish() {
  let at = t_parent * NODE + t_slot;
  for (var k = 0u; k < t_width; k++) { atomicStore(&nodes[at + k], ret[k]); }
  if (t_parent == 0u) {
    atomicStore(&ctl[1], 1u);
  } else if (atomicSub(&nodes[t_parent * NODE], 1u) == 1u) {
    push_node(CONT, t_parent);
  }
  pc = HALT;
}
`;

// A join node: [tasks still out, segment to go on with, parent, slot, gen, solo, id,
// width of the answer, sp, fp], then the stack, then the answers of the tasks. It may
// take the room of several nodes. A task that is alone starts a new generation: its
// tasks get the next one, and what comes after them the one after that.
const fork = (heap: boolean) => `fn fork(answers: u32, kids: u32, after: u32) -> u32 {
  let count = (HDR + sp + answers + NODE - 1u) / NODE;
  var first: u32;
  var gen = t_gen;
  kid_gen = t_gen;
  if (t_solo == 1u) {
    // Only the root continuation carries t_solo == 1u (spawn always passes solo = 0u), so by
    // induction t_parent == 0u and no ancestor join node exists. Its own previous join node
    // was already copied into S by step() and the join segment, and every descendant of the
    // previous fork finished before CONT ran. No node >= 1 can still be alive, so reusing
    // join nodes from 1 is safe.
    first = 1u;
    if (1u >= P.nodeCap || count > P.nodeCap - 1u) { fail(3u); return 0u; }
    atomicStore(&ctl[2], 1u + count);
    kid_gen = t_gen + 1u;
    gen = t_gen + 2u;${heap ? "\n    atomicStore(&ctl[4], 1u);" : ""}
  } else {
    first = atomicAdd(&ctl[2], count);
    if (first >= P.nodeCap || count > P.nodeCap - first) { fail(3u); return 0u; }
  }
  let at = first * NODE;
  let head = array<u32, 10>(kids, after, t_parent, t_slot, gen, t_solo, t_id, t_width, sp, fp);
  for (var k = 0u; k < HDR; k++) { atomicStore(&nodes[at + k], head[k]); }
  for (var k = 0u; k < sp; k++) { atomicStore(&nodes[at + HDR + k], S[k]); }
  return at;
}

fn spawn(fid: u32, node: u32, slot: u32) -> u32 {
  ${heap ? "let id = atomicAdd(&ctl[4], 1u);\n  if (id >= MANY) { fail(6u); }" : "let id = 0u;"}
  return push(fid, node / NODE, slot, id, kid_gen, 0u);
}

// Put the lane's stack aside into a node so the next dispatch can pick up at the same segment.
// A task that already owns a yield node reuses it, growing its capacity by 2x when the stack deepens.
fn pause() {
  if (dead || atomicLoad(&ctl[0]) != 0u) { pc = HALT; return; }
  ${heap ? "let extra = 1u + loc_have * 2u;\n  let need = (HDR + sp + extra + NODE - 1u) / NODE;" : "let need = (HDR + sp + NODE - 1u) / NODE;"}
  var first = y_node;
  var cap = y_cap;
  if (t_solo == 1u) {
    first = 1u;
    cap = need;
    if (1u >= P.nodeCap || need > P.nodeCap - 1u) { fail(3u); return; }
    atomicStore(&ctl[2], 1u + need);
  } else if (first == 0u || cap < need) {
    let max_need = (HDR + STACK + ${heap ? "17u + " : ""}NODE - 1u) / NODE;
    cap = min(max_need, select(need, max(need, cap * 2u), cap > 0u));
    first = atomicAdd(&ctl[2], cap);
    if (first >= P.nodeCap || cap > P.nodeCap - first) { fail(3u); return; }
  }
  let solo = select(t_solo, 2u, t_solo == 0u && !forking);
  let at = first * NODE;
  let head = array<u32, 10>(cap, pc, t_parent, t_slot, t_gen, solo, t_id, t_width, sp, fp);
  for (var k = 0u; k < HDR; k++) { atomicStore(&nodes[at + k], head[k]); }
  for (var k = 0u; k < sp; k++) { atomicStore(&nodes[at + HDR + k], S[k]); }${heap ? `
  atomicStore(&nodes[at + HDR + sp], loc_live | (loc_have << 8u) | (loc_in << 16u));
  for (var k = 0u; k < loc_have; k++) {
    atomicStore(&nodes[at + HDR + sp + 1u + k], loc_at[k]);
    atomicStore(&nodes[at + HDR + sp + 1u + loc_have + k], loc_sz[k]);
  }` : ""}
  if (in_place) {
    let at_t = my_lane * TASK;
    tout[at_t] = YIELD;
    tout[at_t + 6u] = first;
    atomicStore(&ctl[9], 1u);
    _ = atomicAdd(&ctl[11], 1u);
    _ = atomicMax(&aout[3], P.want);
    _ = atomicMax(&aout[0], (P.want - 1u) / 64u + 1u);
    if (atomicLoad(&ctl[5]) == P.stopYield) { atomicStore(&ctl[5], P.stopYield + 1u); }
  } else {
    push_node(YIELD, first);
    if (!dead && atomicLoad(&ctl[5]) == P.stopYield) { atomicStore(&ctl[5], P.stopYield + 1u); }
  }
  pc = HALT;
}
`;

// A lane takes one task. A task that goes on after a fork takes its stack back from
// the node; any other starts with its arguments in the first frame.
const step = ({ entries, arrays, loops, approximate }: Shader) => `@compute @workgroup_size(64)
fn step(@builtin(global_invocation_id) lane: vec3<u32>) {
  if (lane.x >= ain[3] || atomicLoad(&ctl[0]) != 0u || atomicLoad(&ctl[6]) != 0u) { return; }
  my_lane = lane.x;
  let mode = atomicLoad(&ctl[10]);
  ip_disp = mode == 1u || (mode == 0u && ain[3] == P.want && P.want > 1u && P.want * 2u <= P.taskCap);
  in_place = ip_disp && my_lane < P.want;
  let at = my_lane * TASK;
  let fid = tin[at];
  if (fid == EMPTY) {
    if (in_place) { tout[at] = EMPTY; }
    return;
  }
  let live = select(ain[3], max(1u, atomicLoad(&ctl[12])), mode != 0u);
  let by_lane = select(P.slice, 0xffffffffu, P.slice == 0u);
  let by_wg = select(max(1u, P.work / max(1u, (live + 15u) >> 4u)), 0xffffffffu, P.work == 0u);
  limit = min(by_lane, by_wg);
  ${loops ? "cap_at" : "let cap_at"} = select(P.stepCap + 1u, 0xffffffffu, P.stepCap == 0xffffffffu);
  stop_at = min(limit, cap_at);${approximate ? "\n  f_exact = f_fma_exact();" : ""}
  if (fid == CONT || fid == YIELD) {
    let idx = tin[at + 6u];
    cur = idx * NODE;
    if (fid == YIELD) {
      y_node = idx;
      y_cap = atomicLoad(&nodes[cur]);
    }
    pc = atomicLoad(&nodes[cur + 1u]);
    t_parent = atomicLoad(&nodes[cur + 2u]);
    t_slot = atomicLoad(&nodes[cur + 3u]);
    t_gen = atomicLoad(&nodes[cur + 4u]);
    t_solo = atomicLoad(&nodes[cur + 5u]);
    t_id = atomicLoad(&nodes[cur + 6u]);
    t_width = atomicLoad(&nodes[cur + 7u]);
    sp = atomicLoad(&nodes[cur + 8u]);
    fp = atomicLoad(&nodes[cur + 9u]);
    for (var k = 0u; k < sp; k++) { S[k] = atomicLoad(&nodes[cur + HDR + k]); }${arrays ? `
    if (fid == YIELD) {
      let loc = atomicLoad(&nodes[cur + HDR + sp]);
      loc_live = loc & 0xffu;
      loc_have = (loc >> 8u) & 0xffu;
      loc_in = loc >> 16u;
      for (var k = 0u; k < loc_have; k++) {
        loc_at[k] = atomicLoad(&nodes[cur + HDR + sp + 1u + k]);
        loc_sz[k] = atomicLoad(&nodes[cur + HDR + sp + 1u + loc_have + k]);
      }
    }` : ""}
  } else {
    t_parent = tin[at + 1u];
    t_slot = tin[at + 2u];
    t_id = tin[at + 3u];
    t_gen = tin[at + 4u];
    t_solo = tin[at + 5u];
    for (var k = 6u; k < TASK; k++) { S[k - 4u] = tin[at + k]; }
    switch (fid) {
${entries.map((e, fid) => `      case ${fid}u: { pc = ${e.seg}u; sp = ${e.frame}; t_width = ${e.answer}u; }`).join("\n")}
      default: { fail(7u); }
    }
  }
  forking = !ip_disp && ain[3] < P.want && t_solo != 2u;
  loop {${loops ? `
    if (pc != HALT && !dead && !returning && ran_loop && steps >= limit - (limit >> 2u)) {
      let sw = 16u + ((my_lane >> 10u) & 15u);
      let sb = 1u << ((my_lane >> 5u) & 31u);
      if (steps >= limit) { _ = atomicOr(&ctl[sw], sb); }
      else if ((atomicLoad(&ctl[sw]) & sb) != 0u) { break; }
    }` : ""}
    if (pc == HALT || dead || (!returning && steps >= limit) || tick()) { break; }
    returning = false;
    run();
  }
  if (pc != HALT && !dead) { pause(); }
  else if (in_place) { tout[my_lane * TASK] = EMPTY; }
}

@compute @workgroup_size(1)
fn reset() {
  if (atomicLoad(&ctl[5]) != P.stopYield) {
    if (atomicAdd(&ctl[6], 1u) == 0u) { atomicStore(&aout[0], 0u); }
    return;
  }${loops ? "\n  for (var k = 16u; k < 32u; k++) { atomicStore(&ctl[k], 0u); }" : ""}
  let had_y = atomicExchange(&ctl[9], 0u);
  let had_p = atomicExchange(&ctl[8], 0u);
  atomicStore(&ctl[12], atomicExchange(&ctl[11], 0u));
  atomicStore(&ctl[10], select(select(0u, 2u, had_p != 0u), 1u, had_y != 0u));
  atomicStore(&aout[0], 0u);
  atomicStore(&aout[1], 1u);
  atomicStore(&aout[2], 1u);
  atomicStore(&aout[3], 0u);
}
`;

export function shader(s: Shader): string {
  const consts = [`TASK = ${s.task}u`, `NODE = ${s.node}u`, `STACK = ${STACK}u`, `HDR = ${HDR}u`, "HALT = 0xffffffffu", "CONT = 0xffffffffu", "YIELD = 0xfffffffeu", "EMPTY = 0xfffffffdu",
    ...[...s.frames].map(([name, words]) => `${name} = ${words}u`)];
  const segments = [...s.segments].map(([id, lines]) => `fn s${id}() {\n${lines.join("\n")}\n}`);
  const run = `fn run() {\n  switch (pc) {\n${[...s.segments.keys()].map((id) => `    case ${id}u: { s${id}(); }`).join("\n")}\n    default: { fail(7u); }\n  }\n}\n`;
  return [
    `// The kernel of ${s.fn}!. Written by bend2rattle; do not edit.`,
    BUFFERS, s.heap ? HEAP : "", ...consts.map((c) => `const ${c};`), `var<private> ret: array<u32, ${s.ret}>;`,
    state(s.loops), fork(s.arrays), s.arrays ? ARRAYS : "", s.nodes ? NODES : "",
    OPERATIONS, s.natDiv ? NAT_DIVMOD : "", FLOAT_FIX, s.approximate ? FLOATS : "", s.elementary ? ELEMENTARY : "",
    ...s.functions, ...segments, run, step(s),
  ].filter((part) => part !== "").join("\n");
}
