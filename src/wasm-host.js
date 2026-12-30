// not Bend: Wasm host validation and wire encoding for JavaScript callers.
// The edge between JavaScript and the WebAssembly module next to this file.
// Written by bend2rattle; do not edit.
//
// Values look as they do in the module that `bend file.bend -o file.mjs` writes:
// a constructor is {$: "Name", field: value}, a Nat, U32 or F32 is a number, a
// Char or String is a string, an Array is an array, and a proof is null.
//
// Scalar exports take and return values directly. On the wire, values cross as
// 32-bit words. A type that can hold itself in its last field, such as a list,
// is a chain: JavaScript sends its length, its end and then its links, last one
// first. So neither side needs a stack as deep as the list is long.

const WORD = 2 ** 32;
const float = new DataView(new ArrayBuffer(4));

/** Get the module's bytes, in a browser or from a file, and compile them. */
export async function load(url) {
  if (url.protocol === "file:") {
    const { readFile } = await import("node:fs/promises");
    return WebAssembly.compile(await readFile(url));
  }
  const response = await fetch(url);
  if (!response.ok) throw new Error(`${url}: HTTP ${response.status}`);
  return WebAssembly.compile(await response.arrayBuffer());
}

/** What is left of a String or an Array while it is taken apart. */
class Text { constructor(chars, at) { this.chars = chars; this.at = at; } }
class Span { constructor(items, from, to) { this.items = items; this.from = from; this.to = to; } }

function wrong(wanted, value) {
  const got = value === null ? "null" : typeof value === "object" ? `{$: ${JSON.stringify(value.$)}}` : `${typeof value} ${String(value)}`;
  return new TypeError(`expected ${wanted}, got ${got.slice(0, 80)}`);
}

export function scalarInput(type, value) {
  switch (type) {
    case "Bool":
      if (typeof value !== "boolean") throw wrong("a boolean", value);
      return value ? 1 : 0;
    case "Nat":
      if (!Number.isSafeInteger(value) || value < 0) throw wrong("a Nat, a whole number from 0 to 2^53 - 1", value);
      return value;
    case "U32": case "F32":
      if (typeof value !== "number") throw wrong("a number", value);
      return type === "U32" ? value >>> 0 : value;
    default: throw new Error(`unknown scalar type ${type}`);
  }
}

function natAnswer(value) {
  if (value > Number.MAX_SAFE_INTEGER) throw new RangeError("the answer has a Nat above 2^53 - 1, which a JavaScript number cannot hold");
  return Number(value);
}

/** The number of a value's constructor, and its fields. */
function open(type, value) {
  if (type.view === "proof") return [0, []];
  if (type.view === "text") {
    if (typeof value === "string") return open(type, new Text([...value.replace(/\p{Cs}/gu, "\uFFFD")], 0));
    if (!(value instanceof Text)) throw wrong("a string", value);
    return value.at === value.chars.length ? [0, []] : [1, [value.chars[value.at], new Text(value.chars, value.at + 1)]];
  }
  if (type.view === "array") {
    if (Array.isArray(value)) {
      if (!Number.isInteger(Math.log2(value.length))) throw new TypeError(`expected an array of 1, 2, 4, 8, ... items, got ${value.length}`);
      return open(type, new Span(value, 0, value.length));
    }
    if (!(value instanceof Span)) throw wrong("an array", value);
    const { items, from, to } = value;
    const half = (from + to) / 2;
    return to - from === 1 ? [0, [items[from]]] : [1, [new Span(items, from, half), new Span(items, half, to)]];
  }
  const tag = typeof value === "object" && value !== null ? type.ctors.findIndex((c) => c.tag === value.$) : -1;
  if (tag < 0) throw wrong(`${type.name} (${type.ctors.map((c) => c.tag).join(", ")})`, value);
  return [tag, type.ctors[tag].fields.map(([name]) => value[name])];
}

/** The value with this constructor and these fields. */
function close(type, tag, fields) {
  if (type.view === "proof") return null;
  if (type.view === "text") return tag === 0 ? "" : fields[0] + fields[1];
  if (type.view === "array") {
    // As in Bend's runtime. An array would not show where such a tree divides.
    if (tag === 1 && fields[0].length !== fields[1].length) throw new RangeError("the answer has an Array whose halves differ in length");
    return tag === 0 ? fields : fields[0].concat(fields[1]);
  }
  const ctor = type.ctors[tag];
  return { $: ctor.tag, ...Object.fromEntries(ctor.fields.map(([name], i) => [name, fields[i]])) };
}

function put(types, type, value, out) {
  switch (type) {
    case "Bool": case "U32":
      out.push(scalarInput(type, value));
      return;
    case "Nat": {
      const n = scalarInput(type, value);
      out.push(n % WORD, Math.floor(n / WORD));
      return;
    }
    case "F32":
      float.setFloat32(0, scalarInput(type, value));
      out.push(value === value ? float.getUint32(0) : 0x7fc00000);
      return;
    case "Char": {
      const chars = typeof value === "string" ? [...value.replace(/\p{Cs}/gu, "\uFFFD")] : [];
      if (chars.length !== 1) throw wrong("one character", value);
      out.push(chars[0].codePointAt(0));
      return;
    }
  }
  const adt = types[type];
  if (adt.view === "text" && typeof value === "string") {
    // The wire stores a chain from its end. Keep the same replacement of
    // unpaired surrogates as the generic Char encoder.
    const chars = [...value.replace(/\p{Cs}/gu, "\uFFFD")];
    out.push(chars.length, 0);
    for (let i = chars.length - 1; i >= 0; i--) out.push(1, chars[i].codePointAt(0));
    return;
  }
  const write = (tag, fields) => {
    if (adt.ctors.length > 1) out.push(tag);
    fields.forEach((field, i) => put(types, adt.ctors[tag].fields[i][1], field, out));
  };
  const links = [];
  let [tag, fields] = open(adt, value);
  while (adt.ctors[tag].link) {
    links.push([tag, fields.slice(0, -1)]);
    [tag, fields] = open(adt, fields.at(-1));
  }
  if (adt.chain) out.push(links.length);
  write(tag, fields);
  for (const [linkTag, linkFields] of links.reverse()) write(linkTag, linkFields);
}

function get(types, type, words) {
  switch (type) {
    case "Bool": return words.next().value === 1;
    case "Nat": {
      const low = words.next().value;
      const high = words.next().value;
      return natAnswer(high * WORD + low);
    }
    case "U32": return words.next().value;
    case "F32":
      float.setUint32(0, words.next().value);
      return float.getFloat32(0);
    case "Char": {
      const code = words.next().value;
      return (code >= 0xd800 && code <= 0xdfff) || code > 0x10ffff ? "\uFFFD" : String.fromCodePoint(code);
    }
  }
  const adt = types[type];
  if (adt.view === "text") {
    const chars = [];
    while (words.next().value === 1) chars.push(get(types, "Char", words));
    return chars.join("");
  }
  const links = [];
  for (;;) {
    const tag = adt.ctors.length > 1 ? words.next().value : 0;
    const { fields, link } = adt.ctors[tag];
    const values = (link ? fields.slice(0, -1) : fields).map(([, field]) => get(types, field, words));
    if (link) {
      links.push([tag, values]);
      continue;
    }
    return links.reduceRight((rest, [linkTag, linkValues]) => close(adt, linkTag, [...linkValues, rest]), close(adt, tag, values));
  }
}

/** Take `n` arguments, all at once or some at a time. */
const collect = (n, f) => (...xs) => xs.length < n ? collect(n - xs.length, (...ys) => f(...xs, ...ys)) : f(...xs);
/** Take `n` more, one at a time: Bend returns a function past the arity of a definition. */
const curry = (n, f) => n === 0 ? f() : (x) => curry(n - 1, (...ys) => f(x, ...ys));

/** Who answers the calls that Bend marks with `!`: nobody, so they run in WebAssembly. */
const nobody = { wants: () => 0, unfit: () => {}, bang: () => -1 };

/** An explicit, instance-local state handle. No shared mutable state between
 * handles or access to a raw Wasm address from a user-supplied JS value. */
export function connectRetained(module, types, functions, plan) {
  const retain = Object.create(null);
  for (const { index, seeds, methods } of plan) {
    for (const seed of seeds) retain[seed] = (...args) => {
      const init = functions[seed];
      let wasm = new WebAssembly.Instance(module).exports;
      let busy = false;
      const close = () => { wasm = undefined; };
      function invoke(target, params, inputs, answer) {
        if (!wasm || busy) throw new Error("Wasm state closed or busy");
        if (inputs.length !== params.length) throw new TypeError(`Expected ${params.length} arguments`);
        busy = true;
        try {
          const data = [];
          params.forEach((type, i) => put(types, type, inputs[i], data));
          if (!wasm) throw new Error("Wasm state closed");
          try {
            const at = wasm.b2r_room(data.length);
            new Uint32Array(wasm.memory.buffer, at >>> 0, data.length).set(data);
            const count = wasm[target]();
            if (answer !== undefined) {
              const result = new Uint32Array(wasm.memory.buffer, wasm.b2r_answer() >>> 0, count >>> 0);
              return get(types, answer, result.values());
            }
          } catch (error) {
            // A trap can leave Rust halfway through a move. Discard this instance.
            close();
            throw error;
          }
        } finally {
          busy = false;
        }
      }
      invoke(`b2r_start${init.call}`, init.params, args);
      const read = Object.create(null);
      const step = Object.create(null);
      for (const name of methods) {
        const f = functions[name];
        const params = f.params.slice(1);
        read[name] = (...xs) => invoke(`b2r_read${f.call}`, params, xs, f.answer);
        if (seeds.includes(name)) step[name] = (...xs) => invoke(`b2r_step${f.call}`, params, xs);
      }
      return Object.freeze({ read: Object.freeze(read), step: Object.freeze(step), close,
        snapshot: () => invoke(`b2r_snapshot${index}`, [], [], init.answer) });
    };
  }
  return Object.freeze(retain);
}

/**
 * Make JavaScript functions of the module's exports. `wait`, if there is one, gets a function that
 * tries the call with a host for those marked calls, and gives a promise of the answer.
 * `forceWire` keeps even scalar calls on the word ABI.
 */
export function connect(module, types) {
  let wasm;
  let host = nobody;
  const words = (at, length) => new Uint32Array(wasm.memory.buffer, at >>> 0, length);
  const write = (values) => {
    const at = wasm.b2r_room(values.length);
    words(at, values.length).set(values);
    return values.length;
  };
  const imports = { b2r: {
    wants: (kernel) => host.wants(kernel),
    unfit: (kernel) => host.unfit(kernel),
    bang: (kernel, args, length, heap, items) => host.bang(kernel, words(args, length).slice(), words(heap, items).slice(), write),
  } };
  const run = (name, answering, invoke) => {
    host = answering;
    try {
      wasm ??= new WebAssembly.Instance(module, imports).exports;
      return invoke(wasm);
    } catch (cause) {
      // What stops halfway leaves its stack and memory as they were. Start afresh next time.
      wasm = undefined;
      if (!(cause instanceof WebAssembly.RuntimeError || cause instanceof RangeError)) throw cause;
      throw new Error(`${name} stopped: a number was too large, the recursion too deep, or a precondition not met`, { cause });
    } finally {
      host = nobody;
    }
  };
  const attempt = ({ name, call, answer }, args, answering) => get(types, answer, run(name, answering, (wasm) => {
    write(args);
    const length = wasm[`b2r_call${call}`]() >>> 0;
    return words(wasm.b2r_answer(), length).values();
  }));
  const direct = ({ name, call, params, answer }, args) => {
    const values = params.map((type, i) => {
      const value = scalarInput(type, args[i]);
      return type === "Nat" ? BigInt(value) : value;
    });
    const result = run(name, nobody, (wasm) => wasm[`b2r_scalar${call}`](...values));
    switch (answer) {
      case "Bool": return result === 1;
      case "U32": return result >>> 0;
      case "F32": return result;
      // WebAssembly exposes i64 as signed; the kernel's Nat is u64.
      case "Nat": return natAnswer(BigInt.asUintN(64, result));
      default: throw new Error(`unknown scalar type ${answer}`);
    }
  };
  return (f, wait, forceWire = false) => collect(f.arity, (...first) => curry(f.params.length - f.arity, (...rest) => {
    const args = [...first.slice(0, f.arity), ...rest];
    if (f.scalar && !wait && !forceWire) return direct(f, args);
    const encode = () => {
      const out = [];
      // A proof says nothing at run time.
      f.params.forEach((type, i) => { if (type !== null) put(types, type, args[i], out); });
      return out;
    };
    if (!wait) return attempt(f, encode(), nobody);
    // Within the promise, so that a wrong value rejects it like any other failure.
    return (async () => {
      const out = encode();
      return wait((answering) => attempt(f, out, answering));
    })();
  }));
}
