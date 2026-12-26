// The arrays of a kernel: items in one heap that every lane shares, and a check
// that no two tasks which run at once can change what the other one sees.

export const HEAP = `@group(0) @binding(7) var<storage, read_write> heap: array<atomic<u32>>;
@group(0) @binding(8) var<storage, read_write> shadow: array<atomic<u32>>;`;

// The shadow of an item says who touched it in this generation: [gen: 8, kind: 4,
// task: 20]. Tasks of one generation run at once, so two of them may only read the
// same item, or only do the same atomic to it; anything else is the error RACE. A
// task that is alone needs no check, and a new generation forgets the old marks.
// An old mark whose generation looks like this one after 256 of them only adds an
// error: the mark that is kept never says less than the task did.
// Kinds: 1 read, 2 write, 3 add, 4 min, 5 max, 6 and, 7 or, 8 xor.
export const ARRAYS = `const MANY = 0xfffffu;

fn touch(i: u32, kind: u32) {
  if (t_solo == 1u) { return; }
  let gen = (t_gen & 0xffu) << 24u;
  loop {
    let old = atomicLoad(&shadow[i]);
    var next = gen | (kind << 20u) | t_id;
    if ((old & 0xff000000u) == gen && (old & 0xf00000u) != 0u) {
      let had = (old >> 20u) & 0xfu;
      let by = old & MANY;
      if (by == t_id) {
        if (had != kind) { next = gen | (2u << 20u) | t_id; }
      } else if (had == kind && kind != 2u) {
        next = gen | (kind << 20u) | MANY;
      } else {
        fail(6u);
        return;
      }
    }
    if (old == next || atomicCompareExchangeWeak(&shadow[i], old, next).exchanged) { return; }
  }
}

// Base takes the index modulo the length.
fn arr_at(start: u32, log: u32, i: u32, kind: u32) -> u32 {
  let at = start + (i & ((1u << (log & 31u)) - 1u));
  touch(at, kind);
  return at;
}
fn arr_get(start: u32, log: u32, i: u32) -> u32 { return atomicLoad(&heap[arr_at(start, log, i, 1u)]); }
fn arr_set(start: u32, log: u32, i: u32, v: u32) { atomicStore(&heap[arr_at(start, log, i, 2u)], v); }
fn arr_swap(start: u32, log: u32, i: u32, v: u32) -> u32 { return atomicExchange(&heap[arr_at(start, log, i, 2u)], v); }
fn arr_add(start: u32, log: u32, i: u32, v: u32) { _ = atomicAdd(&heap[arr_at(start, log, i, 3u)], v); }
fn arr_min(start: u32, log: u32, i: u32, v: u32) { _ = atomicMin(&heap[arr_at(start, log, i, 4u)], v); }
fn arr_max(start: u32, log: u32, i: u32, v: u32) { _ = atomicMax(&heap[arr_at(start, log, i, 5u)], v); }
fn arr_and(start: u32, log: u32, i: u32, v: u32) { _ = atomicAnd(&heap[arr_at(start, log, i, 6u)], v); }
fn arr_or(start: u32, log: u32, i: u32, v: u32) { _ = atomicOr(&heap[arr_at(start, log, i, 7u)], v); }
fn arr_xor(start: u32, log: u32, i: u32, v: u32) { _ = atomicXor(&heap[arr_at(start, log, i, 8u)], v); }

// Scratch arrays of a flat function whose return type holds no array die when it
// returns. Keeping up to 8 freed blocks in private memory (and saving them in the
// task's yield node across pauses) lets a task reuse them across calls without bumping
// ctl[3]. No other task can ever see them (arrays hold one-word items, flat functions
// never share them across a fork, and a yielded task resumes with the same t_id).
var<private> loc_at: array<u32, 8>;
var<private> loc_sz: array<u32, 8>;
var<private> loc_live: u32;
var<private> loc_have: u32;
var<private> loc_in: u32;

// New items are behind all the others, and no other task knows them yet.
fn arr_room(log: u32) -> u32 {
  if (dead) { return 0u; }
  if (log >= 32u) { fail(5u); return 0u; }
  if (loc_in > 0u) {
    for (var i = loc_live; i < loc_have; i++) {
      if (loc_sz[i] == log) {
        let start = loc_at[i];
        loc_at[i] = loc_at[loc_live];
        loc_sz[i] = loc_sz[loc_live];
        loc_at[loc_live] = start;
        loc_sz[loc_live] = log;
        loc_live += 1u;
        return start;
      }
    }
  }
  let start = atomicAdd(&ctl[3], 1u << log);
  if (start > P.heapCap || (1u << log) > P.heapCap - start) { fail(5u); return 0u; }
  if (loc_in > 0u && loc_live < 8u) {
    if (loc_have < 8u) {
      loc_at[loc_have] = loc_at[loc_live];
      loc_sz[loc_have] = loc_sz[loc_live];
      loc_have += 1u;
    }
    loc_at[loc_live] = start;
    loc_sz[loc_live] = log;
    loc_live += 1u;
  }
  return start;
}
fn arr_new(log: u32, v: u32) -> u32 {
  let start = arr_room(log);
  if (dead) { return 0u; }
  let n = 1u << log;
  for (var k = 0u; k < n; k++) { atomicStore(&heap[start + k], v); }
  steps += n >> 4u;
  return start;
}
fn arr_new64(lo: u32, hi: u32, v: u32) -> u32 {
  if (hi != 0u) { fail(5u); return 0u; }
  return arr_new(lo, v);
}
fn arr_clone(old: u32, log: u32) -> u32 {
  let start = arr_room(log);
  if (dead) { return 0u; }
  let n = 1u << log;
  for (var k = 0u; k < n; k++) { atomicStore(&heap[start + k], arr_get(old, log, k)); }
  steps += n >> 4u;
  return start;
}
`;

// Nodes of recursive types live in the same bump arena as arrays. They are written
// once by the lane that allocates them and read thereafter, so no shadow check is needed.
export const NODES = `fn heap_room(words: u32) -> u32 {
  if (dead) { return 0u; }
  let start = atomicAdd(&ctl[3], words);
  if (start > P.heapCap || words > P.heapCap - start) { fail(5u); return 0u; }
  return start;
}
fn heap_get(i: u32) -> u32 {
  if (dead) { return 0u; }
  return atomicLoad(&heap[i]);
}
`;
